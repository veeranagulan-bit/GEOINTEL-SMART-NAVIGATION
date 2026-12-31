"""
GEOINTEL — Smart Nearby Services & Live Navigation Platform
Single-file Flask + Embedded HTML/CSS/JS Application.
"""

from __future__ import annotations

import difflib
import hashlib
import math
import os
import re
import sqlite3
import threading
import time
from datetime import datetime, timezone
from typing import Any
from urllib.parse import urlencode

import requests
from flask import Flask, jsonify, render_template_string, request

app = Flask(__name__)

import tempfile
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
DB_DIR = tempfile.gettempdir() if (os.environ.get("VERCEL") or not os.access(BASE_DIR, os.W_OK)) else BASE_DIR
DB_PATH = os.path.join(DB_DIR, "geointel_history.db")
USER_AGENT = "GEOINTEL-LocationIntelligence/1.0 (https://127.0.0.1:5000; contact@geointel.local)"

OVERPASS_ENDPOINTS = [
    "https://maps.mail.ru/osm/tools/overpass/api/interpreter",
    "https://overpass-api.de/api/interpreter",
]

NOMINATIM_BASE = "https://nominatim.openstreetmap.org"

OSRM_PROFILES = {
    "driving": [
        "https://router.project-osrm.org/route/v1/driving",
        "https://routing.openstreetmap.de/routed-car/route/v1/driving",
    ],
    "walking": [
        "https://routing.openstreetmap.de/routed-foot/route/v1/foot",
        "https://router.project-osrm.org/route/v1/foot",
    ],
    "cycling": [
        "https://routing.openstreetmap.de/routed-bike/route/v1/bicycle",
        "https://router.project-osrm.org/route/v1/bicycle",
    ],
}

_CACHE_LOCK = threading.Lock()
_API_CACHE: dict[str, tuple[float, Any]] = {}
_NOMINATIM_LOCK = threading.Lock()
_LAST_NOMINATIM_TS = 0.0


CATEGORY_DEFINITIONS: dict[str, dict[str, Any]] = {
    "hospitals": {
        "label": "Hospitals",
        "singular": "Hospital",
        "color": "#EF4444",
        "tags": [
            ("amenity", "hospital"),
            ("healthcare", "hospital"),
            ("amenity", "clinic"),
        ],
        "keywords": [
            "hospital", "hospitals", "clinic", "clinics", "medical center",
            "emergency", "health center", "healthcare", "doctor", "trauma",
        ],
    },
    "petrol_bunks": {
        "label": "Petrol Bunks",
        "singular": "Petrol Bunk",
        "color": "#F59E0B",
        "tags": [
            ("amenity", "fuel"),
        ],
        "keywords": [
            "petrol", "petrol bunk", "petrol bunks", "petrol bank", "petrol banks",
            "petrol pump", "gas station", "fuel", "diesel", "cng", "ev charging",
            "bunk", "bunks",
        ],
    },
    "vehicle_service": {
        "label": "Vehicle Service Centers",
        "singular": "Service Center",
        "color": "#2F63FF",
        "tags": [
            ("shop", "car_repair"),
            ("shop", "motorcycle_repair"),
            ("craft", "car_repair"),
            ("amenity", "car_wash"),
        ],
        "keywords": [
            "vehicle service", "service center", "service centers", "car service",
            "car repair", "bike service", "bike repair", "motorcycle", "two wheeler",
            "garage", "mechanic", "workshop", "auto repair", "motors", "tyre",
            "puncture", "tata", "maruti", "hyundai", "honda", "mahindra", "kia",
            "toyota", "bajaj", "tvs", "yamaha", "royal enfield", "hero", "suzuki",
        ],
    },
    "restaurants": {
        "label": "Restaurants",
        "singular": "Restaurant",
        "color": "#22C55E",
        "tags": [
            ("amenity", "restaurant"),
            ("amenity", "fast_food"),
            ("amenity", "cafe"),
        ],
        "keywords": [
            "restaurant", "restaurants", "food", "eat", "dining", "cafe",
            "coffee", "dhaba", "bistro", "fast food", "breakfast", "lunch", "dinner",
        ],
    },
    "hotels": {
        "label": "Hotels",
        "singular": "Hotel",
        "color": "#EC4899",
        "tags": [
            ("tourism", "hotel"),
            ("tourism", "motel"),
            ("tourism", "guest_house"),
            ("tourism", "hostel"),
        ],
        "keywords": [
            "hotel", "hotels", "stay", "lodge", "resort", "motel", "inn", "guest house",
        ],
    },
    "pharmacies": {
        "label": "Pharmacies",
        "singular": "Pharmacy",
        "color": "#A855F7",
        "tags": [
            ("amenity", "pharmacy"),
            ("healthcare", "pharmacy"),
        ],
        "keywords": [
            "pharmacy", "pharmacies", "chemist", "medical store", "medical shop",
            "drugstore", "medicine", "medicines",
        ],
    },
    "atms": {
        "label": "ATMs",
        "singular": "ATM",
        "color": "#00E5FF",
        "tags": [
            ("amenity", "atm"),
        ],
        "keywords": [
            "atm", "atms", "cash", "cash machine", "automated teller",
        ],
    },
    "banks": {
        "label": "Banks",
        "singular": "Bank",
        "color": "#14B8A6",
        "tags": [
            ("amenity", "bank"),
        ],
        "keywords": [
            "bank", "banks", "branch", "credit union",
        ],
    },
    "police_stations": {
        "label": "Police Stations",
        "singular": "Police Station",
        "color": "#6366F1",
        "tags": [
            ("amenity", "police"),
        ],
        "keywords": [
            "police", "police station", "police stations", "cop", "precinct",
        ],
    },
    "bus_stations": {
        "label": "Bus Stations",
        "singular": "Bus Station",
        "color": "#EAB308",
        "tags": [
            ("amenity", "bus_station"),
            ("highway", "bus_stop"),
        ],
        "keywords": [
            "bus", "bus station", "bus stations", "bus stop", "bus stand", "transit",
        ],
    },
    "railway_stations": {
        "label": "Railway Stations",
        "singular": "Railway Station",
        "color": "#8B5CF6",
        "tags": [
            ("railway", "station"),
            ("railway", "halt"),
        ],
        "keywords": [
            "railway", "railway station", "railway stations", "train", "train station",
            "metro", "subway", "rail",
        ],
    },
    "shopping_centers": {
        "label": "Shopping Centers",
        "singular": "Shopping Center",
        "color": "#F43F5E",
        "tags": [
            ("shop", "mall"),
            ("shop", "department_store"),
            ("shop", "supermarket"),
        ],
        "keywords": [
            "shopping", "shopping center", "shopping centers", "mall", "malls",
            "supermarket", "store", "plaza", "market", "grocery",
        ],
    },
}

STOP_WORDS = {
    "find", "search", "show", "me", "near", "nearby", "around", "my", "location",
    "closest", "nearest", "within", "under", "in", "km", "kms", "kilometer",
    "kilometers", "meter", "meters", "m", "the", "a", "an", "to", "for", "of",
    "and", "or", "with", "open", "now", "please", "best", "top", "good",
    "center", "centers", "centre", "centres", "station", "stations", "bunk",
    "bunks", "shop", "shops", "store", "stores", "place", "places",
}


def init_db() -> None:
    """Initialize local SQLite storage for opt-in search and navigation history."""
    with sqlite3.connect(DB_PATH) as conn:
        conn.execute(
            """
            CREATE TABLE IF NOT EXISTS history_entries (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                entry_type TEXT NOT NULL,
                query TEXT,
                category TEXT,
                latitude REAL,
                longitude REAL,
                location_label TEXT,
                destination_name TEXT,
                destination_lat REAL,
                destination_lon REAL,
                destination_address TEXT,
                travel_mode TEXT,
                distance_km REAL,
                created_at TEXT NOT NULL
            )
            """
        )
        conn.commit()


def cache_get(key: str) -> Any | None:
    now = time.time()
    with _CACHE_LOCK:
        item = _API_CACHE.get(key)
        if not item:
            return None
        expires_at, payload = item
        if now > expires_at:
            _API_CACHE.pop(key, None)
            return None
        return payload


def cache_set(key: str, payload: Any, ttl_seconds: int = 90) -> None:
    with _CACHE_LOCK:
        if len(_API_CACHE) > 250:
            oldest = sorted(_API_CACHE.items(), key=lambda kv: kv[1][0])[:50]
            for k, _ in oldest:
                _API_CACHE.pop(k, None)
        _API_CACHE[key] = (time.time() + ttl_seconds, payload)


def validate_coordinates(lat_raw: Any, lon_raw: Any) -> tuple[float, float] | None:
    try:
        lat = float(lat_raw)
        lon = float(lon_raw)
    except (TypeError, ValueError):
        return None
    if not (math.isfinite(lat) and math.isfinite(lon)):
        return None
    if not (-90.0 <= lat <= 90.0 and -180.0 <= lon <= 180.0):
        return None
    return lat, lon


def haversine_meters(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    earth_r = 6371000.0
    p1 = math.radians(lat1)
    p2 = math.radians(lat2)
    dp = math.radians(lat2 - lat1)
    dl = math.radians(lon2 - lon1)
    a = math.sin(dp / 2.0) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2.0) ** 2
    c = 2.0 * math.atan2(math.sqrt(a), math.sqrt(1.0 - a))
    return earth_r * c


def sanitize_url(url: str | None) -> str | None:
    if not url:
        return None
    cleaned = url.strip()
    if not cleaned:
        return None
    if cleaned.startswith(("http://", "https://")):
        return cleaned
    if "." in cleaned and " " not in cleaned and not cleaned.startswith(("javascript:", "data:")):
        return "https://" + cleaned
    return None


def build_osm_address(tags: dict[str, str]) -> str | None:
    if tags.get("addr:full"):
        return tags["addr:full"].strip()
    parts: list[str] = []
    house_street = " ".join(
        p for p in [tags.get("addr:housenumber", "").strip(), tags.get("addr:street", "").strip()] if p
    )
    if house_street:
        parts.append(house_street)
    for key in ("addr:suburb", "addr:neighbourhood", "addr:city", "addr:town", "addr:village", "addr:state", "addr:postcode"):
        val = tags.get(key, "").strip()
        if val and val not in parts:
            parts.append(val)
    return ", ".join(parts) if parts else None


def infer_place_category(tags: dict[str, str], requested_categories: list[str]) -> str:
    for cat_key in requested_categories:
        cfg = CATEGORY_DEFINITIONS.get(cat_key)
        if not cfg:
            continue
        for k, v in cfg["tags"]:
            if tags.get(k) == v:
                return cat_key
    for cat_key, cfg in CATEGORY_DEFINITIONS.items():
        for k, v in cfg["tags"]:
            if tags.get(k) == v:
                return cat_key
    return requested_categories[0] if requested_categories else "custom"


def parse_smart_query(custom_query: str, explicit_categories: list[str], radius_m: int) -> dict[str, Any]:
    raw = (custom_query or "").strip()
    lowered = raw.lower()
    detected_radius = radius_m

    rad_match = re.search(r"(?:within|under|in|radius)\s+(\d+(?:\.\d+)?)\s*(km|kms|kilometer|kilometers|m|meters)\b", lowered)
    if not rad_match:
        rad_match = re.search(r"\b(\d+(?:\.\d+)?)\s*(km|kms)\b", lowered)
    if rad_match:
        val = float(rad_match.group(1))
        unit = rad_match.group(2)
        parsed_m = int(val * 1000) if unit.startswith("k") else int(val)
        detected_radius = max(500, min(25000, parsed_m))

    matched_categories = list(explicit_categories)
    matched_kw_tokens: set[str] = set()

    if lowered:
        # Prevent "petrol bank" from falsely matching "bank"
        keyword_scan_text = re.sub(r"\bpetrol\s+banks?\b", "petrol bunk", lowered)
        for cat_key, cfg in CATEGORY_DEFINITIONS.items():
            for kw in cfg["keywords"]:
                if re.search(r"\b" + re.escape(kw) + r"\b", keyword_scan_text):
                    if cat_key not in matched_categories:
                        matched_categories.append(cat_key)
                    for tok in kw.split():
                        matched_kw_tokens.add(tok)

    cleaned_for_tokens = re.sub(r"\bpetrol\s+banks?\b", "petrol bunk", lowered)
    cleaned_for_tokens = re.sub(r"(?:within|under|in|radius)\s+\d+(?:\.\d+)?\s*(?:km|kms|kilometer|kilometers|m|meters)\b", " ", cleaned_for_tokens)
    cleaned_for_tokens = re.sub(r"[^a-z0-9\s-]", " ", cleaned_for_tokens)

    # Fuzzy fallback for common typos like "hosiptal" -> "hospital", "resturant" -> "restaurant"
    if not matched_categories and cleaned_for_tokens.strip():
        single_kw_to_cat: dict[str, str] = {}
        for cat_key, cfg in CATEGORY_DEFINITIONS.items():
            for kw in cfg["keywords"]:
                if " " not in kw and len(kw) >= 4:
                    single_kw_to_cat.setdefault(kw, cat_key)
        all_kws = list(single_kw_to_cat.keys())
        for tok in cleaned_for_tokens.split():
            if tok in STOP_WORDS or len(tok) < 4:
                continue
            close = difflib.get_close_matches(tok, all_kws, n=1, cutoff=0.76)
            if close:
                matched_cat = single_kw_to_cat[close[0]]
                if matched_cat not in matched_categories:
                    matched_categories.append(matched_cat)
                matched_kw_tokens.add(tok)
                matched_kw_tokens.add(close[0])

    brand_or_terms: list[str] = []
    special_keep = {"bike", "motorcycle", "tata", "maruti", "hyundai", "honda", "mahindra", "kia", "toyota", "bajaj", "tvs", "yamaha", "royal", "enfield", "hero", "suzuki", "ev", "cng", "diesel", "apollo", "fortis", "shell", "indian", "hp", "bharat"}
    for tok in cleaned_for_tokens.split():
        if tok in STOP_WORDS:
            continue
        if tok in special_keep or tok not in matched_kw_tokens:
            if not tok.isdigit() and len(tok) >= 2:
                brand_or_terms.append(tok)

    return {
        "raw_query": raw,
        "categories": matched_categories,
        "radius_m": detected_radius,
        "filter_terms": brand_or_terms,
    }


def overpass_regex_escape(term: str) -> str:
    return re.sub(r"[^a-zA-Z0-9\s-]", "", term).strip()


def run_overpass_query(ql_query: str) -> tuple[list[dict[str, Any]] | None, str | None]:
    last_error = None
    headers = {
        "User-Agent": USER_AGENT,
        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
    }
    for endpoint in OVERPASS_ENDPOINTS:
        try:
            resp = requests.post(
                endpoint,
                data={"data": ql_query},
                headers=headers,
                timeout=20,
            )
            if resp.status_code == 429:
                last_error = f"Overpass rate limit (429) on {endpoint}"
                continue
            if resp.status_code >= 500:
                last_error = f"Overpass server error ({resp.status_code}) on {endpoint}"
                continue
            resp.raise_for_status()
            data = resp.json()
            return data.get("elements", []), None
        except requests.Timeout:
            last_error = f"Overpass timeout on {endpoint}"
        except requests.RequestException as exc:
            last_error = f"Overpass connection error: {exc}"
        except ValueError:
            last_error = f"Invalid JSON response from {endpoint}"
    return None, last_error or "All Overpass mirrors are currently unavailable."


def build_overpass_ql(
    lat: float,
    lon: float,
    radius_m: int,
    categories: list[str],
    name_regex: str | None = None,
) -> str:
    selectors: list[str] = []
    name_filter = f'["name"~"{name_regex}",i]' if name_regex else ""

    if categories:
        for cat_key in categories:
            cfg = CATEGORY_DEFINITIONS.get(cat_key)
            if not cfg:
                continue
            for tag_k, tag_v in cfg["tags"]:
                selectors.append(f'nwr["{tag_k}"="{tag_v}"](around:{radius_m},{lat:.6f},{lon:.6f});')
    elif name_regex:
        selectors.append(f'nwr{name_filter}(around:{radius_m},{lat:.6f},{lon:.6f});')

    body = "\n  ".join(selectors)
    return f"""[out:json][timeout:18];
(
  {body}
);
out center tags 200;"""


def normalize_osm_elements(
    elements: list[dict[str, Any]],
    user_lat: float,
    user_lon: float,
    requested_categories: list[str],
) -> list[dict[str, Any]]:
    seen_ids: set[str] = set()
    places: list[dict[str, Any]] = []

    for el in elements:
        osm_uid = f"{el.get('type', 'node')}/{el.get('id')}"
        if osm_uid in seen_ids:
            continue
        seen_ids.add(osm_uid)

        tags = el.get("tags") or {}
        lat = el.get("lat")
        lon = el.get("lon")
        if lat is None or lon is None:
            center = el.get("center") or {}
            lat = center.get("lat")
            lon = center.get("lon")
        coords = validate_coordinates(lat, lon)
        if not coords:
            continue
        plat, plon = coords

        cat_key = infer_place_category(tags, requested_categories)
        cat_cfg = CATEGORY_DEFINITIONS.get(cat_key)

        raw_name = (tags.get("name") or tags.get("brand") or tags.get("operator") or "").strip()
        if not raw_name:
            if cat_key not in ("atms", "bus_stations", "petrol_bunks"):
                continue
            singular = cat_cfg["singular"] if cat_cfg else "Place"
            raw_name = f"Unnamed {singular} (OSM #{el.get('id')})"

        dist_m = round(haversine_meters(user_lat, user_lon, plat, plon), 1)
        dist_km = round(dist_m / 1000.0, 2)

        phone = (
            tags.get("phone")
            or tags.get("contact:phone")
            or tags.get("contact:mobile")
            or tags.get("mobile")
            or ""
        ).strip() or None
        opening_hours = (tags.get("opening_hours") or "").strip() or None
        website = sanitize_url(tags.get("website") or tags.get("contact:website") or tags.get("url"))
        address = build_osm_address(tags)

        places.append(
            {
                "id": osm_uid,
                "name": raw_name,
                "category": cat_key,
                "category_label": cat_cfg["label"] if cat_cfg else "Custom Search",
                "color": cat_cfg["color"] if cat_cfg else "#2F63FF",
                "latitude": plat,
                "longitude": plon,
                "distance_m": dist_m,
                "distance_km": dist_km,
                "address": address,
                "phone": phone,
                "opening_hours": opening_hours,
                "website": website,
                "brand": (tags.get("brand") or "").strip() or None,
                "operator": (tags.get("operator") or "").strip() or None,
                "osm_url": f"https://www.openstreetmap.org/{osm_uid}",
            }
        )

    places.sort(key=lambda p: p["distance_m"])
    return places


def compute_analytics(places: list[dict[str, Any]], radius_m: int) -> dict[str, Any]:
    total = len(places)
    radius_km = round(radius_m / 1000.0, 1)
    if total == 0:
        return {
            "total_found": 0,
            "nearest": None,
            "farthest": None,
            "average_distance_km": 0.0,
            "within_1km": 0,
            "within_5km": 0,
            "search_radius_km": radius_km,
            "distance_buckets": {"<1 km": 0, "1-3 km": 0, "3-5 km": 0, "5-10 km": 0, "10+ km": 0},
            "category_distribution": {},
        }

    nearest = places[0]
    farthest = places[-1]
    avg_km = round(sum(p["distance_km"] for p in places) / total, 2)
    within_1km = sum(1 for p in places if p["distance_m"] <= 1000)
    within_5km = sum(1 for p in places if p["distance_m"] <= 5000)

    buckets = {"<1 km": 0, "1-3 km": 0, "3-5 km": 0, "5-10 km": 0, "10+ km": 0}
    cat_counts: dict[str, int] = {}

    for p in places:
        d = p["distance_km"]
        if d < 1.0:
            buckets["<1 km"] += 1
        elif d < 3.0:
            buckets["1-3 km"] += 1
        elif d < 5.0:
            buckets["3-5 km"] += 1
        elif d < 10.0:
            buckets["5-10 km"] += 1
        else:
            buckets["10+ km"] += 1

        lbl = p["category_label"]
        cat_counts[lbl] = cat_counts.get(lbl, 0) + 1

    return {
        "total_found": total,
        "nearest": {
            "name": nearest["name"],
            "distance_km": nearest["distance_km"],
            "distance_m": nearest["distance_m"],
            "category_label": nearest["category_label"],
        },
        "farthest": {
            "name": farthest["name"],
            "distance_km": farthest["distance_km"],
            "distance_m": farthest["distance_m"],
            "category_label": farthest["category_label"],
        },
        "average_distance_km": avg_km,
        "within_1km": within_1km,
        "within_5km": within_5km,
        "search_radius_km": radius_km,
        "distance_buckets": buckets,
        "category_distribution": cat_counts,
    }


def nominatim_request(endpoint: str, params: dict[str, Any]) -> tuple[Any | None, str | None]:
    global _LAST_NOMINATIM_TS
    cache_key = "nom:" + endpoint + ":" + hashlib.sha256(urlencode(sorted(params.items())).encode()).hexdigest()
    cached = cache_get(cache_key)
    if cached is not None:
        return cached, None

    with _NOMINATIM_LOCK:
        elapsed = time.time() - _LAST_NOMINATIM_TS
        if elapsed < 1.05:
            time.sleep(1.05 - elapsed)
        try:
            resp = requests.get(
                f"{NOMINATIM_BASE}/{endpoint}",
                params=params,
                headers={"User-Agent": USER_AGENT, "Accept-Language": "en"},
                timeout=10,
            )
            _LAST_NOMINATIM_TS = time.time()
            if resp.status_code == 429:
                return None, "Nominatim rate limit reached. Please retry in a few seconds."
            resp.raise_for_status()
            data = resp.json()
            cache_set(cache_key, data, ttl_seconds=300)
            return data, None
        except requests.Timeout:
            _LAST_NOMINATIM_TS = time.time()
            return None, "Nominatim geocoding service timed out."
        except requests.RequestException as exc:
            _LAST_NOMINATIM_TS = time.time()
            return None, f"Geocoding service error: {exc}"
        except ValueError:
            return None, "Invalid response from Nominatim geocoding service."


@app.route("/")
def index() -> str:
    return render_template_string("{{ html|safe }}", html=HTML_TEMPLATE)


@app.route("/api/nearby")
def api_nearby():
    coords = validate_coordinates(request.args.get("latitude"), request.args.get("longitude"))
    if not coords:
        return jsonify({"error": "Valid latitude and longitude parameters are required."}), 400
    lat, lon = coords

    raw_radius = request.args.get("radius", "5000")
    try:
        radius_m = int(float(raw_radius))
    except ValueError:
        return jsonify({"error": "Invalid radius parameter."}), 400
    radius_m = max(300, min(25000, radius_m))

    category_param = (request.args.get("category") or "").strip()
    explicit_categories = [
        c.strip() for c in category_param.split(",")
        if c.strip() and c.strip() in CATEGORY_DEFINITIONS
    ]
    custom_query = (request.args.get("custom_query") or "").strip()

    if not explicit_categories and not custom_query:
        return jsonify({"error": "Select at least one category or enter a search query."}), 400

    parsed = parse_smart_query(custom_query, explicit_categories, radius_m)
    categories = parsed["categories"]
    effective_radius = parsed["radius_m"]
    filter_terms = parsed["filter_terms"]

    if not categories and not filter_terms:
        return jsonify({"error": "Could not interpret the search query. Try a category or place keyword."}), 400

    cache_key = f"nearby:{lat:.4f}:{lon:.4f}:{effective_radius}:{','.join(sorted(categories))}:{' '.join(filter_terms)}"
    cached = cache_get(cache_key)
    if cached is not None:
        return jsonify({**cached, "cached": True})

    places: list[dict[str, Any]] = []
    notice: str | None = None
    api_error: str | None = None

    is_bike_query = any(t in ("bike", "motorcycle", "two", "wheeler") for t in filter_terms)

    if filter_terms and not categories:
        safe_terms = [overpass_regex_escape(t) for t in filter_terms if overpass_regex_escape(t)]
        regex = "|".join(safe_terms)
        if regex:
            ql = build_overpass_ql(lat, lon, effective_radius, [], name_regex=regex)
            elements, api_error = run_overpass_query(ql)
            if elements is not None:
                places = normalize_osm_elements(elements, lat, lon, [])

    if not places and categories:
        ql_broad = build_overpass_ql(lat, lon, effective_radius, categories, name_regex=None)
        elements_broad, broad_err = run_overpass_query(ql_broad)
        if elements_broad is not None:
            all_cat_places = normalize_osm_elements(elements_broad, lat, lon, categories)
            if is_bike_query:
                bike_matches = [
                    p for p in all_cat_places
                    if any(w in (p["name"] + " " + (p["brand"] or "")).lower() for w in ("bike", "motor", "two", "bajaj", "tvs", "yamaha", "hero", "honda", "royal", "suzuki", "ktm"))
                ]
                if bike_matches:
                    places = bike_matches
                else:
                    places = all_cat_places
                    if all_cat_places:
                        notice = f"No bike-specific tags matched in OpenStreetMap within {effective_radius/1000:.1f} km; showing all nearby Vehicle Service Centers."
            elif filter_terms:
                term_matches = [
                    p for p in all_cat_places
                    if any(t in (p["name"] + " " + (p["brand"] or "") + " " + (p["operator"] or "")).lower() for t in filter_terms)
                ]
                if term_matches:
                    places = term_matches
                else:
                    places = all_cat_places
                    if all_cat_places:
                        notice = f"No exact '{' '.join(filter_terms)}' matches found in OpenStreetMap within {effective_radius/1000:.1f} km; showing all {CATEGORY_DEFINITIONS[categories[0]]['label']} nearby."
            else:
                places = all_cat_places
            api_error = None
        else:
            api_error = api_error or broad_err

    cat_singular = CATEGORY_DEFINITIONS[categories[0]]["singular"] if categories else ""
    clean_fallback = " ".join(filter_terms) if filter_terms else ""
    if clean_fallback and cat_singular and clean_fallback.lower() not in cat_singular.lower():
        fallback_query = f"{clean_fallback} {cat_singular}"
    else:
        fallback_query = clean_fallback or cat_singular or custom_query

    if not places and fallback_query and (not categories or api_error):
        deg_lat = effective_radius / 111320.0
        deg_lon = effective_radius / max(10000.0, 111320.0 * abs(math.cos(math.radians(lat))))
        viewbox = f"{lon - deg_lon:.5f},{lat + deg_lat:.5f},{lon + deg_lon:.5f},{lat - deg_lat:.5f}"
        nom_data, nom_err = nominatim_request(
            "search",
            {
                "q": fallback_query,
                "format": "jsonv2",
                "addressdetails": 1,
                "bounded": 1,
                "viewbox": viewbox,
                "limit": 30,
            },
        )
        if isinstance(nom_data, list):
            for item in nom_data:
                coords_item = validate_coordinates(item.get("lat"), item.get("lon"))
                if not coords_item:
                    continue
                plat, plon = coords_item
                dist_m = round(haversine_meters(lat, lon, plat, plon), 1)
                if dist_m <= effective_radius * 1.25:
                    places.append(
                        {
                            "id": f"nom/{item.get('osm_type', 'node')}/{item.get('osm_id', plat)}",
                            "name": (item.get("name") or item.get("display_name", "").split(",")[0]).strip(),
                            "category": categories[0] if categories else "custom",
                            "category_label": CATEGORY_DEFINITIONS[categories[0]]["label"] if categories else "OSM Search Match",
                            "color": CATEGORY_DEFINITIONS[categories[0]]["color"] if categories else "#2F63FF",
                            "latitude": plat,
                            "longitude": plon,
                            "distance_m": dist_m,
                            "distance_km": round(dist_m / 1000.0, 2),
                            "address": item.get("display_name"),
                            "phone": None,
                            "opening_hours": None,
                            "website": None,
                            "brand": None,
                            "operator": None,
                            "osm_url": f"https://www.openstreetmap.org/{item.get('osm_type', 'node')}/{item.get('osm_id', '')}",
                        }
                    )
            places.sort(key=lambda p: p["distance_m"])
            if places:
                api_error = None
                notice = notice or "Results retrieved via OpenStreetMap Nominatim place search."
        elif api_error and nom_err:
            api_error = f"{api_error} | {nom_err}"

    if api_error and not places:
        return jsonify(
            {
                "error": api_error,
                "places": [],
                "analytics": compute_analytics([], effective_radius),
                "interpreted": parsed,
                "source": "OpenStreetMap / Overpass API",
            }
        ), 503

    analytics = compute_analytics(places, effective_radius)
    payload = {
        "places": places,
        "analytics": analytics,
        "interpreted": parsed,
        "notice": notice,
        "source": "OpenStreetMap Overpass API",
        "timestamp": datetime.now(timezone.utc).isoformat(),
    }
    cache_set(cache_key, payload, ttl_seconds=90)
    return jsonify(payload)


@app.route("/api/geocode")
def api_geocode():
    q = (request.args.get("q") or "").strip()
    if len(q) < 2:
        return jsonify({"error": "Provide at least 2 characters to search a location."}), 400
    try:
        limit = max(1, min(10, int(request.args.get("limit", "6"))))
    except ValueError:
        limit = 6

    data, err = nominatim_request(
        "search",
        {
            "q": q,
            "format": "jsonv2",
            "addressdetails": 1,
            "limit": limit,
        },
    )
    if err:
        return jsonify({"error": err, "results": []}), 503

    results = []
    for item in data or []:
        coords = validate_coordinates(item.get("lat"), item.get("lon"))
        if not coords:
            continue
        results.append(
            {
                "display_name": item.get("display_name"),
                "name": item.get("name") or (item.get("display_name") or "").split(",")[0],
                "latitude": coords[0],
                "longitude": coords[1],
                "type": item.get("type"),
                "address": item.get("address") or {},
            }
        )
    return jsonify({"results": results, "source": "OpenStreetMap Nominatim"})


@app.route("/api/reverse-geocode")
def api_reverse_geocode():
    coords = validate_coordinates(request.args.get("latitude"), request.args.get("longitude"))
    if not coords:
        return jsonify({"error": "Valid latitude and longitude are required."}), 400
    lat, lon = coords

    data, err = nominatim_request(
        "reverse",
        {
            "lat": f"{lat:.6f}",
            "lon": f"{lon:.6f}",
            "format": "jsonv2",
            "addressdetails": 1,
            "zoom": 18,
        },
    )
    if err or not isinstance(data, dict):
        return jsonify(
            {
                "error": err or "Unable to reverse-geocode coordinates.",
                "display_name": f"{lat:.5f}, {lon:.5f}",
                "short_label": f"{lat:.4f}°, {lon:.4f}°",
            }
        ), 503

    addr = data.get("address") or {}
    short_parts = [
        addr.get("road") or addr.get("neighbourhood") or addr.get("suburb"),
        addr.get("city") or addr.get("town") or addr.get("village") or addr.get("county"),
        addr.get("state"),
    ]
    short_label = ", ".join(p for p in short_parts if p) or data.get("display_name") or f"{lat:.4f}, {lon:.4f}"

    return jsonify(
        {
            "display_name": data.get("display_name") or short_label,
            "short_label": short_label,
            "address": addr,
            "source": "OpenStreetMap Nominatim",
        }
    )


@app.route("/api/route")
def api_route():
    start = validate_coordinates(request.args.get("start_lat"), request.args.get("start_lon"))
    end = validate_coordinates(request.args.get("end_lat"), request.args.get("end_lon"))
    if not start or not end:
        return jsonify({"error": "Valid start and destination coordinates are required."}), 400

    mode = (request.args.get("mode") or "driving").strip().lower()
    if mode not in OSRM_PROFILES:
        mode = "driving"

    gmaps_url = (
        f"https://www.google.com/maps/dir/?api=1"
        f"&origin={start[0]:.6f},{start[1]:.6f}"
        f"&destination={end[0]:.6f},{end[1]:.6f}"
        f"&travelmode={mode if mode != 'cycling' else 'bicycling'}"
    )

    cache_key = f"route:{mode}:{start[0]:.4f},{start[1]:.4f}:{end[0]:.4f},{end[1]:.4f}"
    cached = cache_get(cache_key)
    if cached is not None:
        return jsonify({**cached, "cached": True})

    coord_path = f"{start[1]:.6f},{start[0]:.6f};{end[1]:.6f},{end[0]:.6f}"
    last_err = None

    for base_url in OSRM_PROFILES[mode]:
        try:
            resp = requests.get(
                f"{base_url}/{coord_path}",
                params={"overview": "full", "geometries": "geojson", "steps": "true"},
                headers={"User-Agent": USER_AGENT},
                timeout=12,
            )
            if resp.status_code >= 400:
                last_err = f"Routing server returned HTTP {resp.status_code}"
                continue
            data = resp.json()
            if data.get("code") != "Ok" or not data.get("routes"):
                last_err = data.get("message") or "No drivable/walkable route found between these coordinates."
                continue

            route = data["routes"][0]
            raw_coords = (route.get("geometry") or {}).get("coordinates") or []
            latlngs = [[c[1], c[0]] for c in raw_coords if len(c) >= 2]

            steps_out = []
            for leg in route.get("legs") or []:
                for st in leg.get("steps") or []:
                    man = st.get("maneuver") or {}
                    steps_out.append(
                        {
                            "name": st.get("name") or "Continue",
                            "type": man.get("type") or "continue",
                            "modifier": man.get("modifier") or "",
                            "distance_m": round(st.get("distance", 0), 1),
                            "duration_s": round(st.get("duration", 0), 1),
                        }
                    )

            payload = {
                "mode": mode,
                "distance_m": round(route.get("distance", 0), 1),
                "duration_s": round(route.get("duration", 0), 1),
                "coordinates": latlngs,
                "steps": steps_out[:40],
                "google_maps_url": gmaps_url,
                "provider": "OSRM",
            }
            cache_set(cache_key, payload, ttl_seconds=60)
            return jsonify(payload)
        except requests.Timeout:
            last_err = "Routing API request timed out."
        except requests.RequestException as exc:
            last_err = f"Routing API connection error: {exc}"
        except ValueError:
            last_err = "Invalid JSON response from routing server."

    straight_m = round(haversine_meters(start[0], start[1], end[0], end[1]), 1)
    return jsonify(
        {
            "error": last_err or "Routing service is currently unavailable.",
            "google_maps_url": gmaps_url,
            "straight_line_distance_m": straight_m,
            "mode": mode,
        }
    ), 503


@app.route("/api/history", methods=["GET", "POST", "DELETE"])
def api_history():
    if request.method == "GET":
        with sqlite3.connect(DB_PATH) as conn:
            conn.row_factory = sqlite3.Row
            rows = conn.execute(
                "SELECT * FROM history_entries ORDER BY id DESC LIMIT 100"
            ).fetchall()
        return jsonify({"items": [dict(r) for r in rows]})

    if request.method == "POST":
        body = request.get_json(silent=True) or {}
        if not body.get("consent_granted"):
            return jsonify({"error": "Location history consent not granted; entry was not saved."}), 403

        entry_type = body.get("entry_type")
        if entry_type not in ("search", "navigation"):
            return jsonify({"error": "entry_type must be 'search' or 'navigation'."}), 400

        coords = validate_coordinates(body.get("latitude"), body.get("longitude"))
        lat, lon = coords if coords else (None, None)

        dest_coords = validate_coordinates(body.get("destination_lat"), body.get("destination_lon"))
        dlat, dlon = dest_coords if dest_coords else (None, None)

        created_at = datetime.now(timezone.utc).isoformat()
        with sqlite3.connect(DB_PATH) as conn:
            cur = conn.execute(
                """
                INSERT INTO history_entries (
                    entry_type, query, category, latitude, longitude, location_label,
                    destination_name, destination_lat, destination_lon, destination_address,
                    travel_mode, distance_km, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    entry_type,
                    (body.get("query") or "")[:200] or None,
                    (body.get("category") or "")[:120] or None,
                    lat,
                    lon,
                    (body.get("location_label") or "")[:240] or None,
                    (body.get("destination_name") or "")[:200] or None,
                    dlat,
                    dlon,
                    (body.get("destination_address") or "")[:260] or None,
                    (body.get("travel_mode") or "")[:32] or None,
                    body.get("distance_km"),
                    created_at,
                ),
            )
            conn.commit()
            new_id = cur.lastrowid
        return jsonify({"id": new_id, "created_at": created_at}), 201

    entry_id = request.args.get("id")
    with sqlite3.connect(DB_PATH) as conn:
        if entry_id:
            try:
                eid = int(entry_id)
            except ValueError:
                return jsonify({"error": "Invalid history entry id."}), 400
            conn.execute("DELETE FROM history_entries WHERE id = ?", (eid,))
        else:
            conn.execute("DELETE FROM history_entries")
        conn.commit()
    return jsonify({"deleted": True})


HTML_TEMPLATE = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover">
<title>GEOINTEL — Smart Nearby Services &amp; Live Navigation</title>
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Anton&family=Archivo:wght@400;500;600;700&family=JetBrains+Mono:wght@400;500;700&display=swap" rel="stylesheet">
<link rel="stylesheet" href="https://unpkg.com/leaflet@1.9.4/dist/leaflet.css" crossorigin="">
<link rel="stylesheet" href="https://unpkg.com/leaflet.markercluster@1.5.3/dist/MarkerCluster.css" crossorigin="">
<link rel="stylesheet" href="https://unpkg.com/leaflet.markercluster@1.5.3/dist/MarkerCluster.Default.css" crossorigin="">
<style>
:root {
  --white: #ffffff;
  --ink: #111111;
  --band: #111111;
  --surface: #171717;
  --surface-2: #1e1e1e;
  --blue: #2f63ff;
  --cyan: #00e5ff;
  --grey: #e9e9e9;
  --muted: rgba(255, 255, 255, 0.62);
  --muted-dark: rgba(17, 17, 17, 0.62);
  --line: rgba(255, 255, 255, 0.14);
  --line-dark: rgba(17, 17, 17, 0.14);
  --success: #22c55e;
  --warning: #f59e0b;
  --danger: #ef4444;
  --cond: 'Anton', 'Arial Narrow', Impact, sans-serif;
  --sans: 'Archivo', system-ui, -apple-system, sans-serif;
  --mono: 'JetBrains Mono', ui-monospace, Menlo, monospace;
}

*, *::before, *::after { box-sizing: border-box; }
html, body {
  margin: 0;
  padding: 0;
  width: 100%;
  min-height: 100%;
  background: var(--band);
  color: #fff;
  font-family: var(--sans);
  -webkit-font-smoothing: antialiased;
  overflow-x: hidden;
}
a { color: inherit; text-decoration: none; }

@media (pointer: fine) {
  body.custom-cursor-active,
  body.custom-cursor-active button,
  body.custom-cursor-active a,
  body.custom-cursor-active .portal {
    cursor: none !important;
  }
  body.custom-cursor-active .leaflet-container,
  body.custom-cursor-active .leaflet-container * {
    cursor: grab !important;
  }
  body.custom-cursor-active .leaflet-interactive {
    cursor: pointer !important;
  }
}

/* ===== PRELOADER & DOCKING LOGO (PLANET JUMPING SPEC IN SWISS-TECH PALETTE) ===== */
.preloader {
  position: fixed;
  inset: 0;
  z-index: 90;
  background: #111111;
  overflow: hidden;
  transition: opacity 0.8s cubic-bezier(.22,1,.36,1), visibility 0.8s ease;
}
.preloader.is-background {
  opacity: 0;
  visibility: hidden;
  pointer-events: none;
  z-index: 0;
}
#preloader-canvas { position: absolute; inset: 0; width: 100%; height: 100%; }
.preloader-shade {
  position: absolute;
  inset: auto 0 0;
  height: 36%;
  background: linear-gradient(to bottom, transparent, rgba(17,17,17,0.95));
  pointer-events: none;
}
.floating-logo {
  position: fixed;
  z-index: 95;
  left: 50%;
  top: 50%;
  width: 64px;
  height: 64px;
  transform: translate(-50%, -50%);
  display: flex;
  align-items: center;
  justify-content: center;
  will-change: left, top, width, height, transform;
  transition:
    left 1.8s cubic-bezier(.16,1,.3,1),
    top 1.8s cubic-bezier(.16,1,.3,1),
    width 1.8s cubic-bezier(.16,1,.3,1),
    height 1.8s cubic-bezier(.16,1,.3,1),
    transform 1.8s cubic-bezier(.16,1,.3,1);
  pointer-events: none;
}
.floating-logo svg { width: 100%; height: 100%; }
.floating-logo.is-docked {
  left: clamp(18px, 2vw, 30px);
  top: 18px;
  width: 34px;
  height: 34px;
  transform: none;
}
.floating-logo.is-settled {
  z-index: 45;
  opacity: 0;
  transition: opacity 0.25s ease;
}
.preloader-meta {
  position: fixed;
  z-index: 92;
  left: 50%;
  top: calc(50% + 52px);
  transform: translateX(-50%);
  text-align: center;
  pointer-events: none;
  transition: opacity 0.5s ease, filter 0.5s ease;
}
.preloader-meta.is-leaving { opacity: 0; filter: blur(8px); }
.preloader-status {
  font-family: var(--mono);
  font-size: 11px;
  letter-spacing: 0.16em;
  text-transform: uppercase;
  color: var(--blue);
  margin-bottom: 6px;
}
.preloader-coords {
  font-family: var(--mono);
  font-size: 11px;
  color: var(--muted);
}
.preloader-count {
  position: fixed;
  z-index: 93;
  left: 50%;
  bottom: clamp(24px, 4vh, 40px);
  display: flex;
  align-items: flex-end;
  gap: 6px;
  transform: translateX(-50%);
  line-height: 1;
  pointer-events: none;
}
.preloader-count > span:first-child {
  font-family: var(--cond);
  font-size: 72px;
  letter-spacing: 0.01em;
  color: #fff;
}
.preloader-count .percent {
  font-family: var(--mono);
  font-size: 20px;
  color: var(--blue);
  padding-bottom: 10px;
}
.preloader-count.is-leaving { animation: preload-count-out 0.75s cubic-bezier(.22,1,.36,1) both; }
@keyframes preload-count-out {
  to { opacity: 0; filter: blur(8px); transform: translate(-50%, -34px); }
}
.skip-preload-btn {
  position: fixed;
  z-index: 96;
  right: 24px;
  bottom: 24px;
  background: rgba(255,255,255,0.08);
  border: 1px solid rgba(255,255,255,0.28);
  color: #fff;
  border-radius: 999px;
  padding: 8px 16px;
  font-family: var(--sans);
  font-size: 11px;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  cursor: pointer;
}
body.preload-complete .skip-preload-btn { opacity: 0; pointer-events: none; }
body:not(.preload-complete) .custom-cursor { opacity: 0 !important; }

/* ===== PORTAL CANVAS ===== */
.portal-canvas {
  position: fixed;
  inset: 0;
  z-index: 75;
  width: 100%;
  height: 100%;
  pointer-events: none;
  opacity: 0;
  transition: opacity 0.25s ease;
}
.portal-canvas.is-active { opacity: 1; }

/* ===== CUSTOM CURSOR ===== */
.custom-cursor {
  display: none;
  position: fixed;
  left: 0;
  top: 0;
  z-index: 120;
  width: 1px;
  height: 1px;
  pointer-events: none;
  opacity: 0;
  transition: opacity 0.2s ease;
}
@media (pointer: fine) { .custom-cursor { display: block; } }
.custom-cursor.is-visible { opacity: 1; }
.custom-cursor.is-map-hover { opacity: 0 !important; }
.cursor-dot, .cursor-orbit {
  position: absolute;
  left: 0;
  top: 0;
  border-radius: 50%;
  transform: translate(-50%, -50%);
}
.cursor-dot { width: 8px; height: 8px; background: var(--blue); }
.cursor-orbit {
  width: 32px;
  height: 32px;
  border: 1px solid var(--blue);
  background: rgba(47, 99, 255, 0.10);
  transition: transform 0.26s cubic-bezier(.22,1,.36,1), border-color 0.2s, background 0.2s;
}
.custom-cursor.is-enter .cursor-orbit {
  transform: translate(-50%, -50%) scale(1.45);
  border-color: #fff;
  background: rgba(47, 99, 255, 0.22);
}
.cursor-label {
  position: absolute;
  top: 24px;
  left: 0;
  font-family: var(--mono);
  font-size: 10px;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  color: #fff;
  background: #111;
  border: 1px solid var(--blue);
  padding: 3px 8px;
  border-radius: 999px;
  white-space: nowrap;
  opacity: 0;
  transition: opacity 0.2s ease;
}
.custom-cursor.is-enter .cursor-label { opacity: 1; }

/* ===== EXPERIENCE SHELL & CHROME ===== */
.chrome { transition: opacity 0.45s ease, filter 0.45s ease; }
.experience.is-transitioning .chrome { opacity: 0; filter: blur(8px); pointer-events: none; }

body:not(.intro-ready) .nav-bar,
body:not(.intro-ready) .hero-stagger { opacity: 0; }
.intro-ready .nav-bar { animation: reveal-down 0.8s cubic-bezier(.22,1,.36,1) 0.05s both; }
.content-revealing .hero-stagger-1 { animation: title-rise 0.85s cubic-bezier(.16,1,.3,1) 0.06s both; }
.content-revealing .hero-stagger-2 { animation: fact-rise 0.7s cubic-bezier(.22,1,.36,1) 0.22s both; }
.content-revealing .hero-stagger-3 { animation: fact-rise 0.7s cubic-bezier(.22,1,.36,1) 0.36s both; }
.content-revealing .hero-stagger-4 { animation: fact-rise 0.7s cubic-bezier(.22,1,.36,1) 0.48s both; }

@keyframes reveal-down {
  from { opacity: 0; filter: blur(8px); transform: translateY(-16px); }
  to { opacity: 1; filter: blur(0); transform: translateY(0); }
}
@keyframes title-rise {
  from { opacity: 0; filter: blur(8px); transform: translateY(22px); }
  to { opacity: 1; filter: blur(0); transform: translateY(0); }
}
@keyframes fact-rise {
  from { opacity: 0; filter: blur(6px); transform: translateY(14px); }
  to { opacity: 1; filter: blur(0); transform: translateY(0); }
}

/* ===== FREIGHT-SERVICES-HERO HEADER & WHITE UPPER STAGE ===== */
.white-stage {
  position: relative;
  background: var(--white);
  color: var(--ink);
  overflow: hidden;
}
.nav-bar {
  position: sticky;
  top: 0;
  z-index: 40;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 16px;
  padding: 16px clamp(18px, 2.2vw, 34px);
  background: rgba(255, 255, 255, 0.92);
  backdrop-filter: blur(14px);
  border-bottom: 1px solid var(--line-dark);
  color: var(--ink);
}
.brand-slot {
  display: flex;
  align-items: center;
  gap: 10px;
}
.brand-icon {
  width: 34px;
  height: 34px;
  display: flex;
  align-items: center;
  justify-content: center;
  opacity: 0;
  transition: opacity 0.3s ease;
}
body.logo-settled .brand-icon { opacity: 1; }
.logo-word {
  font-family: var(--sans);
  font-weight: 700;
  font-size: 26px;
  letter-spacing: -0.06em;
  line-height: 1;
  color: var(--ink);
}
.nav-links {
  display: flex;
  align-items: center;
  gap: clamp(14px, 2vw, 28px);
}
.nav-link {
  border: 0;
  background: transparent;
  padding: 6px 0;
  font-family: var(--sans);
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  color: var(--ink);
  cursor: pointer;
  position: relative;
  transition: color 0.2s;
}
.nav-link:hover, .nav-link.active { color: var(--blue); }
.nav-link.active::after {
  content: '';
  position: absolute;
  left: 0;
  right: 0;
  bottom: -2px;
  height: 2px;
  background: var(--blue);
}
.nav-right {
  display: flex;
  align-items: center;
  gap: 10px;
}
.cta-pill-dark {
  display: inline-flex;
  align-items: center;
  gap: 8px;
  padding: 10px 16px;
  border: 1px solid var(--ink);
  border-radius: 999px;
  background: transparent;
  color: var(--ink);
  font-family: var(--sans);
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  cursor: pointer;
  transition: background 0.2s, color 0.2s;
}
.cta-pill-dark:hover {
  background: var(--ink);
  color: #fff;
}
.gps-status-chip {
  display: inline-flex;
  align-items: center;
  gap: 7px;
  font-family: var(--mono);
  font-size: 11px;
  color: var(--muted-dark);
  max-width: 220px;
}
.gps-status-chip .dot {
  width: 8px;
  height: 8px;
  border-radius: 50%;
  background: var(--warning);
  flex-shrink: 0;
}
.gps-status-chip.is-live .dot { background: var(--success); box-shadow: 0 0 8px var(--success); }
.gps-status-chip.is-manual .dot { background: var(--blue); }
.gps-status-chip.is-error .dot { background: var(--danger); }
.gps-status-chip span { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

.mobile-menu-btn {
  display: none;
  border: 1px solid var(--ink);
  background: transparent;
  color: var(--ink);
  border-radius: 999px;
  padding: 8px 14px;
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.08em;
  text-transform: uppercase;
  cursor: pointer;
}
@media (max-width: 1060px) {
  .nav-links { display: none; }
  .mobile-menu-btn { display: inline-flex; align-items: center; }
}
.mobile-drawer {
  display: none;
  position: fixed;
  inset: 67px 0 0;
  z-index: 60;
  background: var(--white);
  color: var(--ink);
  padding: 24px;
  flex-direction: column;
  gap: 10px;
}
.mobile-drawer.is-open { display: flex; }
.mobile-drawer .nav-link {
  text-align: left;
  padding: 14px 16px;
  border-bottom: 1px solid var(--line-dark);
  font-size: 14px;
}

/* Giant Background Kinetic Watermark (Freight Services Hero .giant) */
.hero-stage {
  position: relative;
  max-width: 1440px;
  margin: 0 auto;
  padding: 28px clamp(18px, 2.5vw, 38px) 38px;
}
.giant-watermark {
  position: absolute;
  left: 0;
  bottom: -14px;
  margin: 0;
  white-space: nowrap;
  font-family: var(--cond);
  font-size: clamp(110px, 16vw, 240px);
  line-height: 0.8;
  letter-spacing: -0.01em;
  text-transform: uppercase;
  color: var(--grey);
  mix-blend-mode: darken;
  pointer-events: none;
  user-select: none;
  z-index: 0;
  transform: translate3d(var(--gx, 0px), 0, 0);
  will-change: transform;
}
.speed-readout {
  font-family: var(--mono);
  font-size: 11px;
  letter-spacing: 0.06em;
  color: #222;
  margin: 0 0 14px;
  position: relative;
  z-index: 2;
}
.hero-grid {
  position: relative;
  z-index: 2;
  display: grid;
  grid-template-columns: 1.25fr 0.75fr;
  gap: 28px;
  align-items: center;
}
@media (max-width: 1000px) {
  .hero-grid { grid-template-columns: 1fr; }
}
.hero-title {
  font-family: var(--cond);
  font-size: clamp(46px, 5.6vw, 82px);
  font-weight: 400;
  line-height: 0.94;
  letter-spacing: 0.005em;
  text-transform: uppercase;
  margin: 0 0 14px;
  color: var(--ink);
}
.hero-title .accent { color: var(--blue); }
.hero-subtitle {
  font-size: 15px;
  line-height: 1.55;
  color: var(--muted-dark);
  max-width: 580px;
  margin: 0 0 22px;
}

/* Location Card on Crisp White Stage */
.location-card {
  background: rgba(255, 255, 255, 0.94);
  border: 1px solid var(--ink);
  border-radius: 16px;
  padding: 18px 20px;
  box-shadow: 0 18px 40px rgba(17, 17, 17, 0.08);
  transition: transform 0.25s ease-out;
  transform-style: preserve-3d;
}
.location-card-top {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 14px;
  margin-bottom: 14px;
}
.radar-badge { display: flex; align-items: center; gap: 12px; }
.radar-ring {
  position: relative;
  width: 42px;
  height: 42px;
  border-radius: 50%;
  border: 1px solid rgba(47, 99, 255, 0.45);
  background: rgba(47, 99, 255, 0.08);
  display: flex;
  align-items: center;
  justify-content: center;
  flex-shrink: 0;
}
.radar-sweep {
  position: absolute;
  inset: 0;
  border-radius: 50%;
  background: conic-gradient(from 0deg, rgba(47, 99, 255, 0.65), transparent 95deg);
  animation: radar-spin 3.2s linear infinite;
  opacity: 0.45;
}
.radar-ring.is-scanning .radar-sweep { animation-duration: 1s; opacity: 1; }
@keyframes radar-spin { to { transform: rotate(360deg); } }
.radar-core { width: 9px; height: 9px; border-radius: 50%; background: var(--blue); z-index: 1; }

.loc-telemetry-grid {
  display: grid;
  grid-template-columns: repeat(3, minmax(0, 1fr));
  gap: 10px;
}
@media (max-width: 640px) { .loc-telemetry-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
.light-cell {
  border: 1px solid var(--line-dark);
  border-radius: 10px;
  padding: 9px 11px;
  background: #fafafa;
}
.light-cell .telemetry-label {
  font-family: var(--mono);
  font-size: 9.5px;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--muted-dark);
  margin-bottom: 3px;
}
.light-cell .telemetry-value {
  font-size: 12.5px;
  font-weight: 600;
  color: var(--ink);
  word-break: break-word;
}
.light-cell .telemetry-value.mono { font-family: var(--mono); color: var(--blue); }

.manual-loc-bar {
  margin-top: 12px;
  padding-top: 12px;
  border-top: 1px solid var(--line-dark);
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
}
.manual-loc-results { margin-top: 8px; display: flex; flex-direction: column; gap: 6px; }
.manual-loc-item {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 10px;
  padding: 9px 12px;
  border: 1px solid var(--line-dark);
  border-radius: 10px;
  background: #fff;
  font-size: 12px;
  cursor: pointer;
}
.manual-loc-item:hover { border-color: var(--blue); background: rgba(47,99,255,0.05); }

/* 3D Portal Preview on White Stage */
.portal-wrap {
  width: 100%;
  max-width: 310px;
  margin: 0 auto;
  display: flex;
  flex-direction: column;
  align-items: center;
}
.portal-heading {
  width: 100%;
  display: flex;
  justify-content: space-between;
  align-items: center;
  margin-bottom: 10px;
  font-family: var(--mono);
  font-size: 11px;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--muted-dark);
}
.portal-heading strong { font-family: var(--sans); color: var(--ink); font-size: 13px; margin-left: 6px; }
.portal {
  position: relative;
  display: block;
  width: 100%;
  aspect-ratio: 320 / 335;
  padding: 0;
  border: 1px solid var(--ink);
  border-radius: 54px;
  background: #111;
  cursor: pointer;
  overflow: hidden;
  box-shadow: 0 24px 48px rgba(17, 17, 17, 0.22);
}
.portal-inner-canvas { width: 100%; height: 100%; display: block; }
.portal-overlay-hud {
  position: absolute;
  inset: 0;
  display: flex;
  flex-direction: column;
  justify-content: space-between;
  padding: 18px;
  pointer-events: none;
  background: linear-gradient(to bottom, rgba(17,17,17,0.2), transparent 40%, rgba(17,17,17,0.88));
}
.portal-pill {
  align-self: center;
  padding: 5px 12px;
  border-radius: 999px;
  background: rgba(17, 17, 17, 0.85);
  border: 1px solid rgba(47, 99, 255, 0.7);
  font-family: var(--mono);
  font-size: 10px;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  color: #fff;
}
.portal-cta-label { text-align: center; font-family: var(--cond); font-size: 20px; letter-spacing: 0.02em; text-transform: uppercase; color: #fff; }
.portal-cta-sub { text-align: center; font-size: 11px; color: rgba(255,255,255,0.68); margin-top: 2px; }

/* ===== FREIGHT-SERVICES-HERO DARK BAND STRIP (#111111) ===== */
.dark-band-strip {
  background: var(--band);
  color: #fff;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 36px clamp(18px, 2.5vw, 38px);
}
.band-inner {
  max-width: 1440px;
  margin: 0 auto;
  display: flex;
  align-items: flex-start;
  justify-content: space-between;
  gap: 44px;
  overflow-x: auto;
  scrollbar-width: thin;
}
.lead { flex: none; display: flex; gap: 36px; align-items: flex-start; }
.lead h2 {
  margin: 0;
  font-family: var(--cond);
  font-size: clamp(34px, 3.6vw, 50px);
  font-weight: 400;
  line-height: 0.96;
  letter-spacing: 0.005em;
  text-transform: uppercase;
  white-space: nowrap;
}
.lead h2 span { display: block; }
.lead h2 .b { color: var(--blue); }
.lead-copy { width: 220px; font-size: 12.5px; line-height: 1.55; color: var(--muted); }
.lead-copy p { margin: 0 0 10px; }

.service-cards-strip {
  flex: 1 1 auto;
  display: flex;
  margin: 0;
  padding: 0;
  list-style: none;
}
.service-strip-card {
  min-width: 205px;
  flex: 1 1 0;
  padding: 0 22px;
  border-left: 1px solid rgba(255, 255, 255, 0.12);
  transition: border-color 0.25s;
}
.service-strip-card:hover { border-left-color: var(--blue); }
.service-strip-card svg { display: block; width: 32px; height: 32px; margin-bottom: 18px; }
.service-strip-card h3 {
  margin: 0 0 8px;
  font-family: var(--cond);
  font-size: 22px;
  font-weight: 400;
  line-height: 1;
  letter-spacing: 0.01em;
  text-transform: uppercase;
  transition: color 0.2s;
}
.service-strip-card:hover h3 { color: var(--blue); }
.service-strip-card p { margin: 0; font-size: 12px; line-height: 1.5; color: var(--muted); }
@media (max-width: 1120px) {
  .band-inner { flex-direction: column; gap: 28px; }
  .lead { flex-direction: column; gap: 14px; }
  .lead-copy { width: 100%; max-width: 480px; }
  .service-cards-strip { width: 100%; display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 18px; }
  .service-strip-card { min-width: 0; padding: 0 0 0 16px; }
}
@media (max-width: 600px) {
  .service-cards-strip { grid-template-columns: 1fr; }
}

/* ===== BUTTONS & INPUTS ===== */
.btn {
  display: inline-flex;
  align-items: center;
  justify-content: center;
  gap: 8px;
  border: 1px solid transparent;
  border-radius: 999px;
  padding: 11px 20px;
  font-family: var(--sans);
  font-size: 11px;
  font-weight: 600;
  letter-spacing: 0.1em;
  text-transform: uppercase;
  cursor: pointer;
  transition: all 0.22s cubic-bezier(.22,1,.36,1);
  text-decoration: none;
}
.btn:active { transform: scale(0.97); }
.btn-primary {
  background: var(--blue);
  color: #fff;
  border-color: var(--blue);
}
.btn-primary:hover {
  background: #1e50ea;
  box-shadow: 0 10px 26px rgba(47, 99, 255, 0.36);
  transform: translateY(-1px);
}
.btn-dark {
  background: var(--ink);
  color: #fff;
  border-color: var(--ink);
}
.btn-dark:hover { background: var(--blue); border-color: var(--blue); }
.btn-secondary {
  background: transparent;
  border-color: rgba(255, 255, 255, 0.34);
  color: #fff;
}
.btn-secondary:hover { background: #fff; color: var(--ink); border-color: #fff; }
.btn-outline-dark {
  background: transparent;
  border-color: var(--ink);
  color: var(--ink);
}
.btn-outline-dark:hover { background: var(--ink); color: #fff; }
.btn-danger {
  background: rgba(239, 68, 68, 0.14);
  border-color: rgba(239, 68, 68, 0.55);
  color: #FCA5A5;
}
.btn-danger:hover { background: var(--danger); color: #fff; }
.btn-sm { padding: 7px 14px; font-size: 10.5px; }

.input-field {
  width: 100%;
  background: #181818;
  border: 1px solid var(--line);
  border-radius: 12px;
  padding: 12px 15px;
  color: #fff;
  font-family: var(--sans);
  font-size: 14px;
  outline: none;
  transition: border-color 0.2s, box-shadow 0.2s;
}
.input-field:focus {
  border-color: var(--blue);
  box-shadow: 0 0 0 3px rgba(47, 99, 255, 0.22);
}
.input-field.light {
  background: #fff;
  color: var(--ink);
  border-color: var(--line-dark);
}
.input-field.light::placeholder { color: #71717A; }

/* ===== MAIN WORKSPACE (DARK BAND #111111) ===== */
.main-wrap {
  max-width: 1440px;
  margin: 0 auto;
  padding: 30px clamp(18px, 2.4vw, 38px) 72px;
}
.view-section { display: none; }
.view-section.is-active { display: block; animation: view-enter 0.35s ease; }
@keyframes view-enter {
  from { opacity: 0; }
  to { opacity: 1; }
}
body.map-fullscreen-active { overflow: hidden !important; }
body.map-fullscreen-active .nav-bar { display: none !important; }
body.map-fullscreen-active .chrome { filter: none !important; transform: none !important; }
body.map-fullscreen-active .view-section.is-active { animation: none !important; transform: none !important; filter: none !important; }

.arch-panel {
  background: var(--surface);
  border: 1px solid var(--line);
  border-radius: 18px;
  padding: clamp(20px, 2.4vw, 28px);
  margin-bottom: 24px;
}
.section-header {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: flex-end;
  gap: 14px;
  margin-bottom: 18px;
}
.section-title {
  font-family: var(--cond);
  font-size: clamp(26px, 2.6vw, 36px);
  font-weight: 400;
  text-transform: uppercase;
  letter-spacing: 0.01em;
  margin: 0;
}
.section-sub { color: var(--muted); font-size: 13px; margin: 4px 0 0; }

/* Search Shell */
.search-bar-shell {
  display: flex;
  flex-wrap: wrap;
  gap: 10px;
  align-items: center;
  padding: 8px;
  border-radius: 16px;
  background: #0d0d0d;
  border: 1px solid var(--line);
}
.search-bar-shell:focus-within { border-color: var(--blue); }
.search-bar-shell .input-field { flex: 1 1 280px; border: 0; background: transparent; box-shadow: none !important; }

.radius-pills { display: flex; flex-wrap: wrap; gap: 6px; align-items: center; }
.radius-pill {
  border: 1px solid var(--line);
  background: transparent;
  color: var(--muted);
  padding: 7px 13px;
  border-radius: 999px;
  font-family: var(--mono);
  font-size: 11px;
  cursor: pointer;
  transition: all 0.2s;
}
.radius-pill.active { background: var(--blue); border-color: var(--blue); color: #fff; }

.suggestions-row { display: flex; flex-wrap: wrap; gap: 8px; margin-top: 12px; align-items: center; }
.suggestion-chip {
  background: transparent;
  border: 1px solid var(--line);
  color: var(--muted);
  padding: 6px 12px;
  border-radius: 999px;
  font-size: 12px;
  cursor: pointer;
  transition: all 0.2s;
}
.suggestion-chip:hover { color: #fff; border-color: var(--blue); background: rgba(47, 99, 255, 0.14); }
.suggestion-chip.active { background: var(--blue); border-color: var(--blue); color: #fff; box-shadow: 0 0 16px rgba(47, 99, 255, 0.42); }
.dest-quick-picks { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 12px; align-items: center; }
.dest-quick-pick {
  border: 1px solid var(--line);
  background: rgba(255, 255, 255, 0.04);
  color: var(--muted);
  padding: 5px 11px;
  border-radius: 999px;
  font-size: 11.5px;
  cursor: pointer;
  transition: all 0.2s;
}
.dest-quick-pick:hover { color: #fff; border-color: var(--blue); }
.dest-quick-pick.active { background: var(--blue); border-color: var(--blue); color: #fff; }

.category-grid {
  display: grid;
  grid-template-columns: repeat(6, minmax(0, 1fr));
  gap: 10px;
  margin-top: 18px;
}
@media (max-width: 1180px) { .category-grid { grid-template-columns: repeat(4, minmax(0, 1fr)); } }
@media (max-width: 720px) { .category-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }

.cat-card {
  position: relative;
  display: flex;
  flex-direction: column;
  align-items: flex-start;
  gap: 8px;
  padding: 14px;
  border-radius: 14px;
  background: #141414;
  border: 1px solid var(--line);
  color: #fff;
  cursor: pointer;
  text-align: left;
  transition: transform 0.2s, border-color 0.2s, background 0.2s;
}
.cat-card:hover { transform: translateY(-2px); border-color: rgba(255,255,255,0.4); }
.cat-card.is-selected {
  border-color: var(--blue);
  background: rgba(47, 99, 255, 0.16);
}
.cat-icon {
  width: 32px;
  height: 32px;
  border-radius: 8px;
  display: flex;
  align-items: center;
  justify-content: center;
  font-size: 15px;
}
.cat-name { font-size: 12.5px; font-weight: 600; line-height: 1.25; }
.cat-check {
  position: absolute;
  top: 10px;
  right: 10px;
  width: 8px;
  height: 8px;
  border-radius: 50%;
  background: var(--blue);
  opacity: 0;
}
.cat-card.is-selected .cat-check { opacity: 1; }

/* Analytics */
.stats-grid {
  display: grid;
  grid-template-columns: repeat(7, minmax(0, 1fr));
  gap: 10px;
  margin-bottom: 18px;
}
@media (max-width: 1280px) { .stats-grid { grid-template-columns: repeat(4, minmax(0, 1fr)); } }
@media (max-width: 680px) { .stats-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
.stat-card {
  background: #121212;
  border: 1px solid var(--line);
  border-radius: 14px;
  padding: 14px;
}
.stat-label { font-family: var(--mono); font-size: 10px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); }
.stat-value { font-family: var(--cond); font-size: 28px; letter-spacing: 0.01em; color: #fff; margin: 4px 0 2px; }
.stat-sub { font-size: 11px; color: var(--blue); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

.charts-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; }
@media (max-width: 900px) { .charts-grid { grid-template-columns: 1fr; } }
.chart-box { background: #121212; border: 1px solid var(--line); border-radius: 14px; padding: 16px; min-height: 250px; }
.chart-title { font-family: var(--mono); font-size: 11px; text-transform: uppercase; letter-spacing: 0.08em; color: #e5e5e5; margin: 0 0 12px; }
.chart-canvas-wrap { position: relative; height: 200px; }

/* Workspace Split: Results + Live Interactive Map */
.workspace-split {
  display: grid;
  grid-template-columns: 0.95fr 1.05fr;
  gap: 22px;
  align-items: start;
}
@media (max-width: 1140px) {
  .workspace-split { grid-template-columns: 1fr; }
  #map-column { order: -1; }
}

.filters-bar {
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
  align-items: center;
  margin-bottom: 14px;
  padding: 10px;
  border-radius: 12px;
  background: #111;
  border: 1px solid var(--line);
}
.filter-select {
  background: #181818;
  border: 1px solid var(--line);
  color: #fff;
  border-radius: 999px;
  padding: 6px 12px;
  font-size: 11.5px;
  outline: none;
}
.filter-toggle {
  padding: 6px 11px;
  border-radius: 999px;
  border: 1px solid var(--line);
  background: transparent;
  color: var(--muted);
  font-size: 11.5px;
  cursor: pointer;
}
.filter-toggle.active { border-color: var(--blue); color: #fff; background: rgba(47, 99, 255, 0.22); }

.results-list {
  display: grid;
  grid-template-columns: 1fr;
  gap: 10px;
  max-height: 760px;
  overflow-y: auto;
  padding-right: 4px;
}
.results-list.is-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); }
@media (max-width: 680px) { .results-list.is-grid { grid-template-columns: 1fr; } }

.result-card {
  padding: 15px;
  border-radius: 14px;
  background: #121212;
  border: 1px solid var(--line);
  transition: transform 0.22s, border-color 0.22s, box-shadow 0.22s;
  animation: result-stagger 0.48s cubic-bezier(.22,1,.36,1) both;
  animation-delay: calc(var(--stagger-i, 0) * 40ms);
}
@keyframes result-stagger {
  from { opacity: 0; transform: translateY(12px); }
  to { opacity: 1; transform: translateY(0); }
}
.result-card:hover { transform: translateY(-2px); border-color: var(--blue); }
.result-card.is-nearest { border-color: rgba(47, 99, 255, 0.75); }
.result-card.is-selected { border-color: var(--cyan); box-shadow: 0 0 22px rgba(0, 229, 255, 0.14); }
.result-top { display: flex; justify-content: space-between; align-items: flex-start; gap: 10px; }
.result-name { font-size: 14.5px; font-weight: 700; margin: 0; }
.result-badges { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 6px; }
.badge {
  display: inline-flex;
  align-items: center;
  padding: 3px 9px;
  border-radius: 999px;
  font-family: var(--mono);
  font-size: 10px;
  background: rgba(255,255,255,0.06);
  border: 1px solid var(--line);
}
.badge-nearest { background: rgba(47, 99, 255, 0.22); border-color: var(--blue); color: #93C5FD; }
.badge-open { background: rgba(34, 197, 94, 0.16); border-color: var(--success); color: #86EFAC; }
.badge-closed { background: rgba(239, 68, 68, 0.16); border-color: var(--danger); color: #FCA5A5; }
.dist-pill { font-family: var(--mono); font-size: 12.5px; font-weight: 700; color: var(--blue); white-space: nowrap; }
.result-meta { font-size: 12px; color: var(--muted); display: flex; flex-direction: column; gap: 4px; margin: 10px 0 12px; }
.result-meta a { color: #93C5FD; }
.result-actions { display: flex; flex-wrap: wrap; gap: 8px; }

/* ===== INTERACTIVE LIVE MAP + GLOWING SEARCH MARKERS + TOUCH NAV PREVIEW ===== */
.map-portal-shell {
  position: relative;
  border-radius: 20px;
  overflow: hidden;
  border: 1px solid var(--line);
  background: #0d0d0d;
  transition: border-radius 0.45s cubic-bezier(.16,1,.3,1);
}
.map-portal-shell.has-glow-results {
  border-color: rgba(47, 99, 255, 0.65);
  box-shadow: 0 0 38px rgba(47, 99, 255, 0.18);
}
.map-portal-toolbar {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 10px;
  padding: 12px 16px;
  background: #141414;
  border-bottom: 1px solid var(--line);
}
.map-stage { position: relative; width: 100%; height: 560px; }
#leaflet-map { width: 100%; height: 100%; background: #0d0d0d; }

body.dark-map-tiles .leaflet-tile-pane {
  filter: invert(100%) hue-rotate(195deg) brightness(90%) contrast(96%) saturate(82%);
}
body.dark-map-tiles .leaflet-control-attribution {
  background: rgba(17, 17, 17, 0.8) !important;
  color: #94A3B8 !important;
}

.map-portal-shell.is-fullscreen {
  position: fixed !important;
  inset: 0 !important;
  width: 100vw !important;
  height: 100vh !important;
  height: 100dvh !important;
  z-index: 999 !important;
  border-radius: 0 !important;
  border: 0 !important;
  display: flex;
  flex-direction: column;
}
.map-portal-shell.is-fullscreen .map-stage { flex: 1 1 auto; height: auto !important; min-height: 0; }

/* User Pulsing Beacon */
.user-beacon { position: relative; width: 26px; height: 26px; }
.user-beacon-pulse {
  position: absolute;
  inset: -12px;
  border-radius: 50%;
  background: rgba(47, 99, 255, 0.45);
  animation: beacon-ping 1.9s cubic-bezier(0, 0, 0.2, 1) infinite;
}
.user-beacon-core {
  position: absolute;
  inset: 4px;
  border-radius: 50%;
  background: var(--blue);
  border: 3px solid #FFFFFF;
  box-shadow: 0 0 18px rgba(47, 99, 255, 0.95);
}
@keyframes beacon-ping {
  0% { transform: scale(0.5); opacity: 0.95; }
  80%, 100% { transform: scale(2.2); opacity: 0; }
}

/* GLOWING SEARCH RESULT BEACONS ON MAP */
.poi-glow-wrap {
  position: relative;
  width: 36px;
  height: 36px;
  display: flex;
  align-items: center;
  justify-content: center;
}
.poi-glow-halo {
  position: absolute;
  inset: -6px;
  border-radius: 50%;
  background: var(--poi-color, #2f63ff);
  opacity: 0.42;
  filter: blur(6px);
  animation: poi-glow-pulse 1.8s ease-in-out infinite;
}
.poi-glow-ring {
  position: absolute;
  inset: -3px;
  border-radius: 50%;
  border: 2px solid var(--poi-color, #2f63ff);
  opacity: 0.85;
  animation: poi-ring-expand 2.1s cubic-bezier(0, 0, 0.2, 1) infinite;
}
.poi-marker-core {
  position: relative;
  z-index: 2;
  width: 30px;
  height: 30px;
  border-radius: 50% 50% 50% 0;
  transform: rotate(-45deg);
  background: var(--poi-color, #2f63ff);
  border: 2px solid #fff;
  display: flex;
  align-items: center;
  justify-content: center;
  box-shadow: 0 0 18px var(--poi-color, #2f63ff), 0 0 32px rgba(255, 255, 255, 0.32);
  transition: transform 0.2s ease, box-shadow 0.2s ease;
}
.poi-glow-wrap.is-hovered .poi-marker-core,
.poi-glow-wrap.is-active .poi-marker-core {
  transform: rotate(-45deg) scale(1.22);
  box-shadow: 0 0 26px #fff, 0 0 42px var(--poi-color, #2f63ff);
}
.poi-marker-core span { transform: rotate(45deg); font-size: 12px; color: #fff; }
@keyframes poi-glow-pulse {
  0%, 100% { transform: scale(0.92); opacity: 0.4; }
  50% { transform: scale(1.38); opacity: 0.82; }
}
@keyframes poi-ring-expand {
  0% { transform: scale(0.75); opacity: 0.9; }
  100% { transform: scale(1.85); opacity: 0; }
}

/* TOUCH / HOVER FLOATING NAVIGATION PREVIEW ON MAP */
.map-touch-preview {
  position: absolute;
  left: 14px;
  right: 14px;
  bottom: 14px;
  z-index: 950;
  background: rgba(17, 17, 17, 0.94);
  border: 1px solid var(--blue);
  border-radius: 16px;
  padding: 14px 16px;
  backdrop-filter: blur(16px);
  box-shadow: 0 18px 46px rgba(0, 0, 0, 0.65), 0 0 24px rgba(47, 99, 255, 0.25);
  display: none;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  flex-wrap: wrap;
  animation: fact-rise 0.28s cubic-bezier(.22,1,.36,1) both;
}
.map-touch-preview.is-visible { display: flex; }
.map-portal-shell.is-navigating .map-touch-preview { display: none !important; }

.leaflet-popup-content-wrapper, .leaflet-popup-tip {
  background: #141414 !important;
  color: #fff !important;
  border: 1px solid var(--blue);
}

/* Destination Preview Card */
.dest-preview-card {
  margin-top: 18px;
  padding: 20px;
  border-radius: 18px;
  background: #141414;
  border: 1px solid var(--blue);
}
.telemetry-cell {
  background: #111;
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 10px 12px;
}
.telemetry-label { font-family: var(--mono); font-size: 9.5px; text-transform: uppercase; letter-spacing: 0.08em; color: var(--muted); margin-bottom: 4px; }
.telemetry-value { font-size: 13px; font-weight: 600; color: #fff; word-break: break-word; }
.telemetry-value.mono { font-family: var(--mono); color: var(--blue); }
.mode-pills { display: flex; gap: 8px; flex-wrap: wrap; }
.mode-pill {
  padding: 8px 14px;
  border-radius: 999px;
  border: 1px solid var(--line);
  background: transparent;
  color: var(--muted);
  font-size: 11px;
  font-weight: 600;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  cursor: pointer;
}
.mode-pill.active { background: var(--blue); border-color: var(--blue); color: #fff; }

/* Live Navigation Overlay HUD */
.nav-hud-overlay {
  display: none;
  position: absolute;
  top: 16px;
  left: 16px;
  right: 16px;
  z-index: 1000;
  pointer-events: none;
  justify-content: space-between;
  align-items: flex-start;
  gap: 14px;
  flex-wrap: wrap;
}
.map-portal-shell.is-fullscreen.is-navigating .nav-hud-overlay { display: flex; }
.nav-hud-panel {
  pointer-events: auto;
  width: min(410px, 100%);
  background: rgba(17, 17, 17, 0.92);
  border: 1px solid var(--blue);
  border-radius: 18px;
  padding: 18px;
  backdrop-filter: blur(18px);
  box-shadow: 0 20px 50px rgba(0, 0, 0, 0.65);
}
.nav-hud-label { font-family: var(--mono); font-size: 10px; letter-spacing: 0.14em; text-transform: uppercase; color: var(--blue); }
.nav-hud-dest { font-family: var(--cond); font-size: 28px; text-transform: uppercase; margin: 4px 0 12px; line-height: 1; }
.nav-metrics-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px; margin-bottom: 12px; }
.nav-metric { background: #141414; border: 1px solid var(--line); border-radius: 10px; padding: 10px; }
.nav-progress-track { height: 6px; border-radius: 999px; background: rgba(255,255,255,0.1); overflow: hidden; margin: 10px 0 12px; }
.nav-progress-fill { height: 100%; width: 0%; background: var(--blue); transition: width 0.5s ease; }
.nav-deviation-alert {
  display: none;
  margin-bottom: 10px;
  padding: 10px 12px;
  border-radius: 10px;
  background: rgba(245, 158, 11, 0.16);
  border: 1px solid var(--warning);
  font-size: 12px;
  color: #FDE68A;
  justify-content: space-between;
  align-items: center;
  gap: 8px;
}
.nav-deviation-alert.is-visible { display: flex; }
.nav-steps-panel {
  pointer-events: auto;
  width: min(320px, 100%);
  max-height: 280px;
  overflow-y: auto;
  background: rgba(17, 17, 17, 0.9);
  border: 1px solid var(--line);
  border-radius: 16px;
  padding: 14px;
  font-size: 12px;
}
.nav-step-row { padding: 7px 0; border-bottom: 1px solid var(--line); display: flex; justify-content: space-between; gap: 8px; }
.nav-step-row:last-child { border-bottom: 0; }

/* Banners, Skeletons, Settings */
.skeleton {
  height: 92px;
  border-radius: 14px;
  background: linear-gradient(90deg, rgba(255,255,255,0.03) 25%, rgba(47,99,255,0.12) 50%, rgba(255,255,255,0.03) 75%);
  background-size: 200% 100%;
  animation: shimmer 1.3s infinite;
}
@keyframes shimmer { 0% { background-position: 200% 0; } 100% { background-position: -200% 0; } }
.state-banner {
  padding: 12px 16px;
  border-radius: 12px;
  font-size: 12.5px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 12px;
  flex-wrap: wrap;
}
.state-banner.info { background: rgba(47, 99, 255, 0.12); border: 1px solid var(--blue); color: #DBEAFE; }
.state-banner.warn { background: rgba(245, 158, 11, 0.14); border: 1px solid var(--warning); color: #FDE68A; }
.state-banner.error { background: rgba(239, 68, 68, 0.14); border: 1px solid var(--danger); color: #FECACA; }
.state-banner.success { background: rgba(34, 197, 94, 0.14); border: 1px solid var(--success); color: #BBF7D0; }
.state-banner.light-info { background: rgba(47, 99, 255, 0.08); border: 1px solid var(--blue); color: var(--ink); }
.state-banner.light-error { background: rgba(239, 68, 68, 0.08); border: 1px solid var(--danger); color: #991B1B; }
.state-banner.light-success { background: rgba(34, 197, 94, 0.10); border: 1px solid var(--success); color: #166534; }
.state-banner.light-warn { background: rgba(245, 158, 11, 0.12); border: 1px solid var(--warning); color: #92400E; }

.empty-state { text-align: center; padding: 38px 18px; color: var(--muted); }
.two-col-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 20px; }
@media (max-width: 860px) { .two-col-grid { grid-template-columns: 1fr; } }

.setting-row { display: flex; justify-content: space-between; align-items: center; gap: 14px; padding: 14px 0; border-bottom: 1px solid var(--line); }
.setting-row:last-child { border-bottom: 0; }
.switch { position: relative; width: 46px; height: 26px; display: inline-block; flex-shrink: 0; }
.switch input { opacity: 0; width: 0; height: 0; }
.switch-slider { position: absolute; inset: 0; border-radius: 999px; background: rgba(255,255,255,0.2); transition: background 0.25s; cursor: pointer; }
.switch-slider:before { content: ''; position: absolute; left: 3px; top: 3px; width: 20px; height: 20px; border-radius: 50%; background: #fff; transition: transform 0.25s; }
.switch input:checked + .switch-slider { background: var(--blue); }
.switch input:checked + .switch-slider:before { transform: translateX(20px); }

@media (prefers-reduced-motion: reduce) {
  *, *::before, *::after { animation-duration: 0.01ms !important; animation-iteration-count: 1 !important; transition-duration: 0.01ms !important; }
  .custom-cursor { display: none !important; }
}
body.reduce-motion *, body.reduce-motion *::before, body.reduce-motion *::after {
  animation-duration: 0.01ms !important; animation-iteration-count: 1 !important; transition-duration: 0.01ms !important;
}

/* ===== NEARBY 3D PICTURE SHELF (VHS-ARCHIVE ANIMATION SYSTEM) ===== */
.vhs-showcase {
  position: relative;
  background: #ECE8E0;
  color: #141414;
  border-radius: 22px;
  border: 1px solid rgba(255, 255, 255, 0.14);
  margin-bottom: 24px;
  padding: 26px 24px 28px;
  overflow: hidden;
  --vhs-H: clamp(230px, 34vh, 330px);
  --vhs-cobalt: #1F3FB0;
  --vhs-ease: cubic-bezier(.2, .8, .2, 1);
  user-select: none;
}
.vhs-grain {
  position: absolute;
  inset: 0;
  pointer-events: none;
  opacity: 0.35;
  background-image: radial-gradient(rgba(20, 20, 20, 0.12) 1px, transparent 0);
  background-size: 6px 6px;
}
.vhs-top-row {
  position: relative;
  z-index: 4;
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 12px;
  margin-bottom: 10px;
  color: var(--vhs-cobalt);
}
.vhs-brand-line {
  display: flex;
  align-items: center;
  gap: 12px;
  font-family: var(--mono);
  font-size: 11px;
  font-weight: 700;
  letter-spacing: 0.14em;
  text-transform: uppercase;
}
.vhs-brand-line i { display: block; width: 34px; height: 1px; background: currentColor; }
.vhs-shelf-wrap {
  position: relative;
  height: calc(var(--vhs-H) + 86px);
  perspective: 1400px;
  perspective-origin: 50% 50%;
  touch-action: pan-y;
  z-index: 5;
}
.vhs-floor {
  position: absolute;
  left: 50%;
  bottom: 12px;
  width: min(94%, calc(var(--vhs-H) * 3.2));
  height: calc(var(--vhs-H) * 0.24);
  transform: translateX(-50%);
  pointer-events: none;
  background: radial-gradient(50% 50% at 50% 40%, rgba(20, 16, 10, 0.28), rgba(20, 16, 10, 0.08) 55%, transparent 74%);
}
.vhs-stage {
  position: absolute;
  left: 50%;
  top: 50%;
  transform-style: preserve-3d;
}
.vhs-tape {
  position: absolute;
  left: 0;
  top: 0;
  transform-style: preserve-3d;
  will-change: transform;
  cursor: pointer;
}
.vhs-face {
  position: absolute;
  top: calc(var(--vhs-H) / -2);
  height: var(--vhs-H);
  backface-visibility: hidden;
  background-size: 100% 100%;
  border-radius: 3px;
}
.vhs-face::after {
  content: "";
  position: absolute;
  inset: 0;
  background: #0d0b08;
  opacity: var(--shade, 0);
  border-radius: inherit;
  pointer-events: none;
}
.vhs-face.sp {
  width: var(--ws);
  left: calc(var(--ws) / -2);
  transform: translateZ(calc(var(--d) / 2));
}
.vhs-face.cv {
  width: var(--d);
  left: calc(var(--d) / -2);
  transform: rotateY(90deg) translateZ(calc(var(--ws) / 2));
  box-shadow: 0 30px 55px -26px rgba(20, 16, 10, 0.65);
}
.vhs-play {
  position: absolute;
  z-index: 12;
  width: 42px;
  height: 42px;
  margin: -21px 0 0 -21px;
  border-radius: 50%;
  border: 1px solid var(--vhs-cobalt);
  color: var(--vhs-cobalt);
  display: grid;
  place-items: center;
  background: rgba(236, 232, 224, 0.92);
  cursor: pointer;
  transform: scale(0);
  transition: background 0.2s, color 0.2s;
}
.vhs-play:hover { background: var(--vhs-cobalt); color: #fff; }
.vhs-play svg { width: 12px; height: 12px; margin-left: 2px; }

.vhs-caption-row {
  position: relative;
  z-index: 6;
  display: grid;
  justify-items: center;
  gap: 8px;
  margin-top: 4px;
}
.vhs-ln { display: block; overflow: hidden; position: relative; }
.vhs-ln > span { display: block; }
.vhs-ln > span + span { position: absolute; left: 0; right: 0; top: 0; }
.vhs-caption-row .vhs-ln { width: min(86%, 560px); text-align: center; }
.vhs-cap-t {
  font-family: var(--cond);
  font-size: clamp(28px, 3.2vw, 42px);
  line-height: 1.05;
  text-transform: uppercase;
  color: var(--vhs-cobalt);
}
.vhs-cap-s {
  font-family: var(--mono);
  font-size: 10px;
  letter-spacing: 0.22em;
  text-transform: uppercase;
  color: var(--vhs-cobalt);
}
.vhs-rule { width: 20px; height: 1px; background: var(--vhs-cobalt); margin: 2px 0; }
.vhs-cap-y { font-family: var(--mono); font-size: 11px; letter-spacing: 0.08em; color: #3f3d38; }

.vhs-arrow {
  position: absolute;
  top: 50%;
  transform: translateY(-50%);
  width: 44px;
  height: 44px;
  border-radius: 50%;
  border: 1px solid rgba(31, 63, 176, 0.35);
  background: rgba(236, 232, 224, 0.85);
  display: grid;
  place-items: center;
  z-index: 15;
  color: var(--vhs-cobalt);
  cursor: pointer;
  transition: background 0.2s, color 0.2s;
}
.vhs-arrow:hover { background: var(--vhs-cobalt); color: #fff; }
.vhs-arrow svg { width: 20px; height: 12px; }
.vhs-arrow.l { left: 16px; }
.vhs-arrow.r { right: 16px; }

.vhs-time {
  position: relative;
  height: 40px;
  margin: 14px 12px 6px;
  z-index: 6;
}
.vhs-time .line { position: absolute; left: 0; right: 0; top: 12px; height: 1px; background: var(--vhs-cobalt); opacity: 0.7; }
.vhs-time .tk { position: absolute; top: 6px; width: 1px; height: 13px; background: var(--vhs-cobalt); opacity: 0.7; }
.vhs-time .tk.mn { top: 9px; height: 7px; opacity: 0.35; }
.vhs-time .yr {
  position: absolute;
  top: 26px;
  transform: translateX(-50%);
  color: var(--vhs-cobalt);
  font-family: var(--mono);
  font-size: 9.5px;
  letter-spacing: 0.05em;
  white-space: nowrap;
}
.vhs-time .yr:first-of-type { transform: none; }
.vhs-time .dot {
  position: absolute;
  top: 12px;
  width: 10px;
  height: 10px;
  margin: -5px 0 0 -5px;
  border-radius: 50%;
  background: var(--vhs-cobalt);
  box-shadow: 0 0 12px rgba(31, 63, 176, 0.55);
}
.vhs-time .hit { position: absolute; inset: -8px 0 0; cursor: pointer; }

/* Ink-bleed Detail Modal (vhs-archive .detail) */
.vhs-detail {
  position: fixed;
  inset: 0;
  z-index: 85;
  background: #F3F0EA;
  color: #141414;
  visibility: hidden;
  display: grid;
  grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
  gap: 4vw;
  padding: 96px 6vw 48px 7vw;
  overflow: hidden;
}
.vhs-detail.show { visibility: visible; }
.vhs-detail .close {
  position: absolute;
  left: 32px;
  top: 24px;
  height: 30px;
  padding: 0 12px;
  border: 1px solid rgba(20, 20, 20, 0.85);
  background: transparent;
  color: #141414;
  font-family: var(--mono);
  font-size: 10.5px;
  letter-spacing: 0.14em;
  text-transform: uppercase;
  cursor: pointer;
}
.vhs-detail .close:hover { background: #141414; color: #fff; }
.vhs-detail .dbrand {
  position: absolute;
  right: 32px;
  top: 30px;
  color: #1F3FB0;
  font-family: var(--mono);
  font-size: 10.5px;
  letter-spacing: 0.14em;
  text-transform: uppercase;
}
.vhs-detail .txtcol { align-self: center; display: grid; gap: 16px; max-width: 540px; }
.vhs-detail h2 {
  margin: 0;
  font-family: var(--cond);
  font-size: clamp(44px, 5.4vw, 80px);
  line-height: 0.94;
  text-transform: uppercase;
  color: #1F3FB0;
}
.vhs-detail .s { font-family: var(--mono); font-size: 11px; letter-spacing: 0.16em; text-transform: uppercase; color: #1F3FB0; }
.vhs-detail .meta { font-family: var(--mono); font-size: 11px; letter-spacing: 0.1em; text-transform: uppercase; color: #6D6A63; }
.vhs-detail p.syn { font-size: 16px; line-height: 1.55; color: #27272A; margin: 0; max-width: 44ch; }
.vhs-detail .poster { align-self: center; justify-self: center; height: min(100%, 76vh); aspect-ratio: 474 / 900; max-width: 100%; }
.vhs-detail .poster svg { width: 100%; height: 100%; display: block; overflow: visible; }
/* ===== MOBILE BOTTOM APP DOCK & COMPLETE PHONE OPTIMIZATION ===== */
.mobile-bottom-nav {
  display: none;
  position: fixed;
  left: 0;
  right: 0;
  bottom: 0;
  z-index: 65;
  background: rgba(14, 14, 16, 0.96);
  backdrop-filter: blur(18px);
  -webkit-backdrop-filter: blur(18px);
  border-top: 1px solid rgba(255, 255, 255, 0.14);
  padding: 6px 8px calc(8px + env(safe-area-inset-bottom));
  justify-content: space-around;
  align-items: center;
  gap: 4px;
}
.mobile-dock-btn {
  flex: 1 1 0;
  min-height: 46px;
  border: 0;
  border-radius: 12px;
  background: transparent;
  color: rgba(255, 255, 255, 0.65);
  display: flex;
  flex-direction: column;
  align-items: center;
  justify-content: center;
  gap: 3px;
  font-family: var(--mono);
  font-size: 9.5px;
  letter-spacing: 0.04em;
  text-transform: uppercase;
  padding: 4px 2px;
  cursor: pointer;
  transition: color 0.18s, background 0.18s;
  -webkit-tap-highlight-color: transparent;
}
.mobile-dock-btn .dock-ico { font-size: 16px; line-height: 1; }
.mobile-dock-btn.active {
  color: #fff;
  background: rgba(47, 99, 255, 0.22);
  box-shadow: inset 0 0 0 1px rgba(47, 99, 255, 0.55);
}
body.map-fullscreen-active .mobile-bottom-nav { display: none !important; }

@media (hover: none), (pointer: coarse) {
  .custom-cursor { display: none !important; }
  html, body, button, a, .portal { -webkit-tap-highlight-color: rgba(47, 99, 255, 0.22); }
}

@media (max-width: 767px) {
  .mobile-bottom-nav { display: flex; }
  .view-section.is-active { padding-bottom: calc(74px + env(safe-area-inset-bottom)); }
  body.map-fullscreen-active .view-section.is-active { padding-bottom: 0 !important; }

  .nav-bar { padding: 10px 14px; gap: 8px; }
  .logo-word { font-size: 20px; }
  .brand-icon { width: 28px; height: 28px; }
  .gps-status-chip { max-width: 110px; font-size: 10px; }
  .cta-pill-dark { padding: 7px 11px; font-size: 10px; letter-spacing: 0.06em; }
  .mobile-menu-btn { padding: 7px 11px; font-size: 10px; min-height: 36px; }
  .mobile-drawer { inset: 53px 0 calc(60px + env(safe-area-inset-bottom)); padding: 18px 16px; overflow-y: auto; }
  .mobile-drawer .nav-link { padding: 14px 12px; font-size: 13px; min-height: 48px; }

  .hero-stage { padding: 18px 14px 26px; }
  .giant-watermark { font-size: 76px; bottom: -6px; }
  .hero-title { font-size: clamp(36px, 9.5vw, 56px); margin-bottom: 10px; }
  .hero-subtitle { font-size: 13.5px; margin-bottom: 16px; }
  .location-card { padding: 14px; border-radius: 14px; }
  .location-card-top .btn { min-height: 42px; flex: 1 1 140px; }
  .portal-wrap { max-width: 100%; }
  .portal { aspect-ratio: 16 / 10; border-radius: 26px; }
  .dark-band-strip { padding: 24px 14px; }

  .main-wrap { padding: 16px 12px 24px; }
  .arch-panel { padding: 16px 14px; border-radius: 16px; margin-bottom: 16px; }
  .section-title { font-size: 24px; }
  .section-header { margin-bottom: 14px; gap: 10px; }
  .btn { min-height: 42px; }
  .btn-sm { min-height: 36px; padding: 7px 12px; }
  .input-field { font-size: 16px; padding: 11px 13px; }

  .radius-pills,
  .suggestions-row,
  #map-quick-glow-bar,
  .dest-quick-picks {
    flex-wrap: nowrap !important;
    overflow-x: auto;
    -webkit-overflow-scrolling: touch;
    scrollbar-width: none;
    padding-bottom: 4px;
    max-width: 100%;
  }
  .radius-pills::-webkit-scrollbar,
  .suggestions-row::-webkit-scrollbar,
  #map-quick-glow-bar::-webkit-scrollbar,
  .dest-quick-picks::-webkit-scrollbar { display: none; }
  .radius-pill,
  .suggestion-chip,
  .dest-quick-pick { flex: 0 0 auto; white-space: nowrap; min-height: 36px; display: inline-flex; align-items: center; }

  .vhs-showcase { --vhs-H: clamp(195px, 32vh, 250px); padding: 16px 12px 20px; border-radius: 18px; }
  .vhs-desktop-hint { display: none; }
  .vhs-arrow { width: 42px; height: 42px; }
  .vhs-play { width: 44px; height: 44px; }
  .vhs-time .yr:nth-of-type(even) { display: none; }
  .vhs-detail { grid-template-columns: 1fr; padding: 64px 16px 28px; overflow-y: auto; gap: 14px; align-content: start; }
  .vhs-detail .close { left: 16px; top: 16px; height: 36px; padding: 0 14px; }
  .vhs-detail .dbrand { right: 16px; top: 24px; font-size: 9.5px; }
  .vhs-detail .poster { order: -1; height: 27svh; min-height: 155px; }
  .vhs-detail h2 { font-size: clamp(32px, 8.5vw, 50px); }
  .vhs-detail p.syn { font-size: 14px; }
  #vhs-watch-scan { width: 100%; min-height: 48px; font-size: 12px; }

  .map-stage { height: clamp(340px, 54dvh, 470px); }
  .map-portal-toolbar { padding: 10px 12px; gap: 8px; }
  .map-touch-preview { left: 10px; right: 10px; bottom: 10px; padding: 12px; border-radius: 14px; }
  .map-touch-preview .btn { width: 100%; min-height: 42px; }
  .dest-preview-card { padding: 16px 14px; border-radius: 16px; }
  #dest-telemetry-grid { grid-template-columns: 1fr !important; }
  .dest-cta-row { width: 100%; }
  .dest-cta-row .btn { flex: 1 1 130px; min-height: 46px; }

  .map-portal-shell.is-fullscreen.is-navigating .nav-hud-overlay {
    top: auto;
    bottom: max(10px, env(safe-area-inset-bottom));
    left: 10px;
    right: 10px;
    flex-direction: column;
    align-items: stretch;
    gap: 8px;
  }
  .nav-hud-panel {
    width: 100%;
    padding: 12px 14px;
    border-radius: 16px;
    max-height: 46dvh;
    overflow-y: auto;
  }
  .nav-hud-dest { font-size: 22px; margin: 2px 0 8px; }
  .nav-metrics-grid { gap: 8px; margin-bottom: 8px; }
  .nav-metric { padding: 8px; }
  .nav-steps-panel { width: 100%; max-height: 115px; padding: 10px 12px; border-radius: 14px; }
  .setting-row { flex-direction: column; align-items: flex-start; gap: 10px; }
}

@media (max-width: 520px) {
  .search-bar-shell { padding: 8px; }
  .search-bar-shell .input-field { flex: 1 1 100%; }
  #smart-search-btn, #clear-search-btn { flex: 1 1 45%; min-height: 44px; }
  .gps-status-chip span { display: none; }
  .gps-status-chip { max-width: none; }
  .category-grid { gap: 8px; }
  .cat-card { padding: 12px 8px; min-height: 82px; }
}
</style>
</head>
<body class="dark-map-tiles">

<!-- ===== CINEMATIC 3-SECOND PRELOADER & DOCKING LOGO ===== -->
<div class="preloader" id="preloader" aria-label="Initializing GEOINTEL">
  <canvas id="preloader-canvas"></canvas>
  <div class="preloader-shade"></div>
</div>
<div class="floating-logo" id="floating-logo" aria-hidden="true">
  <svg viewBox="0 0 64 64" fill="none">
    <circle cx="32" cy="32" r="27" stroke="#2F63FF" stroke-width="2.6"/>
    <circle cx="32" cy="32" r="17" stroke="#FFFFFF" stroke-width="1.6" stroke-dasharray="4 4"/>
    <path d="M32 10L39 29L32 25L25 29L32 10Z" fill="#2F63FF"/>
    <path d="M32 54L25 35L32 39L39 35L32 54Z" fill="#FFFFFF"/>
    <circle cx="32" cy="32" r="4" fill="#FFFFFF"/>
  </svg>
</div>
<div class="preloader-meta" id="preloader-meta">
  <div class="preloader-status">Initializing Location Intelligence...</div>
  <div class="preloader-coords" id="preloader-coords">SCANNING TELEMETRY // --.----° N , --.----° E</div>
</div>
<div class="preloader-count" id="preloader-count" aria-live="polite">
  <span id="preloader-value">0</span><span class="percent">%</span>
</div>
<button class="skip-preload-btn" id="skip-preload-btn" type="button">Skip Intro</button>

<!-- ===== FAKE-3D EXPANDING PORTAL OVERLAY CANVAS ===== -->
<canvas id="portal-canvas" class="portal-canvas" aria-hidden="true"></canvas>

<!-- ===== CUSTOM CURSOR ===== -->
<div class="custom-cursor" id="custom-cursor" aria-hidden="true">
  <span class="cursor-orbit"></span>
  <span class="cursor-dot"></span>
  <span class="cursor-label" id="cursor-label">Enter</span>
</div>

<!-- ===== MAIN EXPERIENCE ===== -->
<main class="experience" id="experience">

  <!-- TOP WHITE ARCHITECTURAL HEADER -->
  <header class="nav-bar chrome">
    <a class="brand-slot" href="#dashboard" data-view-link="dashboard">
      <div class="brand-icon">
        <svg viewBox="0 0 64 64" width="32" height="32" fill="none">
          <circle cx="32" cy="32" r="27" stroke="#2F63FF" stroke-width="3"/>
          <path d="M32 11L39 29L32 25L25 29L32 11Z" fill="#2F63FF"/>
          <path d="M32 53L25 35L32 39L39 35L32 53Z" fill="#111111"/>
          <circle cx="32" cy="32" r="4" fill="#111111"/>
        </svg>
      </div>
      <span class="logo-word">GEOINTEL</span>
    </a>

    <nav class="nav-links" aria-label="Primary navigation">
      <button class="nav-link active" data-view="dashboard" type="button">Dashboard</button>
      <button class="nav-link" data-view="nearby" type="button">Nearby</button>
      <button class="nav-link" data-view="livemap" type="button">Live Map</button>
      <button class="nav-link" data-view="history" type="button">Navigation History</button>
      <button class="nav-link" data-view="settings" type="button">Settings</button>
      <button class="nav-link" data-view="profile" type="button">Profile</button>
    </nav>

    <div class="nav-right">
      <div class="gps-status-chip" id="header-gps-pill">
        <i class="dot"></i>
        <span id="header-gps-text">GPS Standby</span>
      </div>
      <button class="cta-pill-dark" id="header-gps-cta" type="button" data-cursor-label="GPS">Detect GPS</button>
      <button class="mobile-menu-btn" id="mobile-menu-btn" type="button">Menu</button>
    </div>
  </header>

  <div class="mobile-drawer" id="mobile-drawer" aria-label="Mobile Navigation">
    <button class="nav-link active" data-view="dashboard" type="button">Dashboard</button>
    <button class="nav-link" data-view="nearby" type="button">Nearby</button>
    <button class="nav-link" data-view="livemap" type="button">Live Map</button>
    <button class="nav-link" data-view="history" type="button">Navigation History</button>
    <button class="nav-link" data-view="settings" type="button">Settings</button>
    <button class="nav-link" data-view="profile" type="button">Profile</button>
  </div>

  <!-- ================= TAB 1: DASHBOARD ================= -->
  <section class="view-section is-active" id="view-dashboard">

    <!-- FREIGHT-SERVICES-HERO WHITE UPPER STAGE -->
    <div class="white-stage chrome">
      <div class="hero-stage">
        <p class="giant-watermark" id="giant-watermark" aria-hidden="true">GEOINTEL SERVICES</p>
        <p class="speed-readout" id="speed-readout" aria-hidden="true">GPS TELEMETRY // STANDBY</p>

        <div class="hero-grid">
          <div>
            <h1 class="hero-title hero-stagger hero-stagger-1">
              Discover What's <span class="accent">Around You.</span>
            </h1>
            <p class="hero-subtitle hero-stagger hero-stagger-2">
              Find nearby services, analyze locations, and navigate smarter with real-time location intelligence. Search petrol bunks, hospitals, or service centers—watch them glow on the live map, touch to preview routes, and click to navigate.
            </p>

            <!-- Location Detection Card -->
            <div class="location-card hero-stagger hero-stagger-3" id="location-card">
              <div class="location-card-top">
                <div class="radar-badge">
                  <div class="radar-ring" id="gps-radar-ring">
                    <div class="radar-sweep"></div>
                    <div class="radar-core"></div>
                  </div>
                  <div>
                    <div style="font-family:var(--mono);font-size:10px;color:var(--muted-dark);text-transform:uppercase;letter-spacing:0.08em;">Current Location</div>
                    <div style="font-size:14.5px;font-weight:700;color:var(--ink);margin-top:2px;" id="loc-address">Awaiting GPS detection or manual search</div>
                  </div>
                </div>
                <div style="display:flex;gap:8px;flex-wrap:wrap;">
                  <button class="btn btn-dark" id="detect-gps-btn" type="button" data-cursor-label="Detect">
                    DETECT MY LIVE LOCATION
                  </button>
                  <button class="btn btn-outline-dark btn-sm" id="toggle-manual-loc-btn" type="button">
                    Manual Search
                  </button>
                </div>
              </div>

              <div id="loc-status-banner" style="display:none;margin-bottom:10px;"></div>

              <div class="loc-telemetry-grid">
                <div class="light-cell">
                  <div class="telemetry-label">Latitude</div>
                  <div class="telemetry-value mono" id="loc-lat">--</div>
                </div>
                <div class="light-cell">
                  <div class="telemetry-label">Longitude</div>
                  <div class="telemetry-value mono" id="loc-lon">--</div>
                </div>
                <div class="light-cell">
                  <div class="telemetry-label">GPS Accuracy</div>
                  <div class="telemetry-value" id="loc-acc">--</div>
                </div>
                <div class="light-cell">
                  <div class="telemetry-label">Location Status</div>
                  <div class="telemetry-value" id="loc-status">Not Detected</div>
                </div>
                <div class="light-cell">
                  <div class="telemetry-label">Last Updated</div>
                  <div class="telemetry-value" id="loc-updated">--</div>
                </div>
                <div class="light-cell">
                  <div class="telemetry-label">Live Tracking</div>
                  <div class="telemetry-value" id="loc-watch-state">Idle</div>
                </div>
              </div>

              <div class="manual-loc-bar" id="manual-loc-bar" style="display:none;">
                <input class="input-field light" id="manual-loc-input" type="text" placeholder="Enter city, street, landmark, or postal code (e.g., MG Road Bengaluru)..." style="flex:1 1 240px;">
                <button class="btn btn-dark btn-sm" id="manual-loc-search-btn" type="button">Set Location</button>
              </div>
              <div class="manual-loc-results" id="manual-loc-results"></div>
            </div>
          </div>

          <!-- 3D Rounded Portal Window -->
          <div class="portal-wrap hero-stagger hero-stagger-4">
            <div class="portal-heading">
              <span>Portal:</span>
              <span><span style="color:var(--blue);">[01]</span> <strong id="portal-target-name">Live Map</strong></span>
            </div>
            <button class="portal" id="portal" type="button" aria-label="Open Fullscreen Map Portal" data-cursor-label="Enter Portal">
              <canvas class="portal-inner-canvas" id="portal-inner-canvas"></canvas>
              <div class="portal-overlay-hud">
                <span class="portal-pill" id="portal-hud-pill">GPS PORTAL READY</span>
                <div>
                  <div class="portal-cta-label" id="portal-cta-title">Launch Map Portal</div>
                  <div class="portal-cta-sub" id="portal-coord-chip">Tilt to inspect · Click to expand</div>
                </div>
              </div>
            </button>
          </div>
        </div>
      </div>
    </div>

    <!-- FREIGHT-SERVICES-HERO DARK BAND STRIP -->
    <section class="dark-band-strip chrome" aria-label="GEOINTEL Capabilities">
      <div class="band-inner">
        <div class="lead">
          <h2>
            <span>Everything your</span>
            <span>journey needs.</span>
            <span class="b">Under one radar.</span>
          </h2>
          <div class="lead-copy">
            <p>From emergency hospitals to petrol bunks and service centers, every search lights up live OpenStreetMap telemetry.</p>
            <p>Touch any glowing beacon on the map to preview routes, or click to navigate directly from your GPS position.</p>
          </div>
        </div>

        <ul class="service-cards-strip">
          <li class="service-strip-card">
            <svg viewBox="0 0 38 38" fill="none" stroke="#fff" stroke-width="1.6" stroke-linejoin="round"><circle cx="19" cy="19" r="14"/><circle cx="19" cy="19" r="6"/><path d="M19 2v6M19 30v6M2 19h6M30 19h6"/></svg>
            <h3>Live GPS<br>Detection</h3>
            <p>High-accuracy browser geolocation with reverse geocoding and continuous watch tracking.</p>
          </li>
          <li class="service-strip-card">
            <svg viewBox="0 0 38 38" fill="none" stroke="#2F63FF" stroke-width="1.8" stroke-linejoin="round"><circle cx="19" cy="16" r="10"/><path d="M19 6v20M9 16h20"/><circle cx="19" cy="16" r="4" fill="#2F63FF"/></svg>
            <h3>Glowing Map<br>Beacons</h3>
            <p>Every matching petrol bunk, hospital, or service center pulses on the dark tactical map.</p>
          </li>
          <li class="service-strip-card">
            <svg viewBox="0 0 38 38" fill="none" stroke="#fff" stroke-width="1.6" stroke-linejoin="round"><path d="M6 30L14 14l10 6 8-14"/><circle cx="32" cy="6" r="3"/><circle cx="6" cy="30" r="3"/></svg>
            <h3>Touch Route<br>Preview</h3>
            <p>Hover or tap any glowing pin to inspect live distance, OSRM ETA, and route path preview.</p>
          </li>
          <li class="service-strip-card">
            <svg viewBox="0 0 38 38" fill="none" stroke="#fff" stroke-width="1.6" stroke-linejoin="round"><path d="M5 19l28-11-11 28-4-13-13-4z"/></svg>
            <h3>Click-to-<br>Navigate</h3>
            <p>Click any glowing result to launch full-screen navigation from your live location to the pin.</p>
          </li>
          <li class="service-strip-card">
            <svg viewBox="0 0 38 38" fill="none" stroke="#fff" stroke-width="1.6" stroke-linejoin="round"><path d="M5 32V18M14 32V10M23 32V22M32 32V6"/></svg>
            <h3>Spatial<br>Analytics</h3>
            <p>Real-time distance rings, density curves, and category breakdowns computed from live OSM data.</p>
          </li>
        </ul>
      </div>
    </section>

    <!-- DASHBOARD WORKSPACE & ANALYTICS -->
    <div class="main-wrap chrome">
      <section class="arch-panel" style="display:flex;justify-content:space-between;align-items:center;gap:16px;flex-wrap:wrap;">
        <div>
          <h2 class="section-title">Command Center</h2>
          <p class="section-sub">Switch tabs to browse the Nearby 3D Picture Archive, scan live services, or navigate on the Interactive Map.</p>
        </div>
        <div style="display:flex;gap:10px;flex-wrap:wrap;">
          <button class="btn btn-primary" type="button" data-view="nearby">Open Nearby 3D &amp; Search</button>
          <button class="btn btn-secondary" type="button" data-view="livemap">Open Live Map</button>
        </div>
      </section>

      <!-- ANALYTICS DASHBOARD -->
      <section class="arch-panel" id="analytics-section" style="display:none;">
        <div class="section-header">
          <div>
            <h2 class="section-title">Nearby Intelligence Analytics</h2>
            <p class="section-sub" id="analytics-subtitle">Calculated strictly from live OpenStreetMap search results.</p>
          </div>
          <span class="badge" id="analytics-source-badge">Source: OpenStreetMap Overpass API</span>
        </div>

        <div class="stats-grid" id="analytics-stats-grid"></div>

        <div class="charts-grid">
          <div class="chart-box">
            <h3 class="chart-title">Nearby Places by Distance Ring</h3>
            <div class="chart-canvas-wrap"><canvas id="chart-distance-buckets"></canvas></div>
          </div>
          <div class="chart-box">
            <h3 class="chart-title">Category Distribution</h3>
            <div class="chart-canvas-wrap"><canvas id="chart-categories"></canvas></div>
          </div>
          <div class="chart-box">
            <h3 class="chart-title">Nearest Places Distance Comparison (km)</h3>
            <div class="chart-canvas-wrap"><canvas id="chart-comparison"></canvas></div>
          </div>
          <div class="chart-box">
            <h3 class="chart-title">Cumulative Spatial Density by Radius</h3>
            <div class="chart-canvas-wrap"><canvas id="chart-density"></canvas></div>
          </div>
        </div>
      </section>
    </div>
  </section>

  <!-- ================= TAB 2: NEARBY (3D PICTURE ARCHIVE + SMART SEARCH + RESULTS) ================= -->
  <section class="view-section" id="view-nearby">
    <div class="main-wrap chrome">

      <!-- NEARBY 3D PICTURE ARCHIVE SHOWCASE (VHS-ARCHIVE ANIMATION) -->
      <section class="vhs-showcase" id="nearby-shelf-section" aria-label="Nearby Services Picture Carousel">
        <div class="vhs-grain" aria-hidden="true"></div>
        <div class="vhs-top-row">
          <div class="vhs-brand-line">
            <span>GEOINTEL NEARBY</span><i></i><span>3D PICTURE ARCHIVE</span>
          </div>
          <div style="display:flex;gap:8px;align-items:center;flex-wrap:wrap;">
            <span class="vhs-desktop-hint" style="font-family:var(--mono);font-size:10px;opacity:0.78;">DRAG, USE ARROWS OR CLICK A COVER TO SCAN ON MAP</span>
            <button class="btn btn-dark btn-sm" id="vhs-scan-active-btn" type="button">Scan Active on Map</button>
          </div>
        </div>

        <div class="vhs-shelf-wrap" id="vhs-shelf">
          <div class="vhs-floor" aria-hidden="true"></div>
          <div class="vhs-stage" id="vhs-stage"></div>
          <button class="vhs-play" id="vhs-play" type="button" aria-label="Open category poster">
            <svg viewBox="0 0 12 12"><path d="M1 0l11 6-11 6z" fill="currentColor"/></svg>
          </button>
          <button class="vhs-arrow l" id="vhs-prev" type="button" aria-label="Previous nearby category">
            <svg viewBox="0 0 24 12"><path d="M6 1L1 6l5 5M1 6h23" fill="none" stroke="currentColor" stroke-width="1.4"/></svg>
          </button>
          <button class="vhs-arrow r" id="vhs-next" type="button" aria-label="Next nearby category">
            <svg viewBox="0 0 24 12"><path d="M18 1l5 5-5 5M23 6H0" fill="none" stroke="currentColor" stroke-width="1.4"/></svg>
          </button>
        </div>

        <div class="vhs-caption-row" aria-live="polite">
          <span class="vhs-ln vhs-cap-t" id="vhs-capT"></span>
          <span class="vhs-ln vhs-cap-s" id="vhs-capS"></span>
          <span class="vhs-rule"></span>
          <span class="vhs-ln vhs-cap-y" id="vhs-capY"></span>
        </div>

        <div class="vhs-time" id="vhs-time" aria-label="Category ruler">
          <span class="line"></span>
          <span class="dot" id="vhs-tdot"></span>
          <span class="hit" id="vhs-thit"></span>
        </div>
      </section>

      <!-- SMART SEARCH ENGINE -->
      <section class="arch-panel" id="search-section">
        <div class="section-header">
          <div>
            <h2 class="section-title">What are you looking for?</h2>
            <p class="section-sub">Type e.g. "petrol", "Find petrol bunks within 5 km", or select categories — matches glow on the live map.</p>
          </div>
          <div class="radius-pills" id="radius-pills" aria-label="Search radius">
            <button class="radius-pill" id="multi-select-toggle" type="button" title="Combine multiple categories in one search">Multi-Select: OFF</button>
            <span style="font-family:var(--mono);font-size:11px;color:var(--muted);margin-left:6px;margin-right:4px;">RADIUS:</span>
            <button class="radius-pill" data-radius="1000" type="button">1 km</button>
            <button class="radius-pill" data-radius="3000" type="button">3 km</button>
            <button class="radius-pill active" data-radius="5000" type="button">5 km</button>
            <button class="radius-pill" data-radius="10000" type="button">10 km</button>
            <button class="radius-pill" data-radius="20000" type="button">20 km</button>
          </div>
        </div>

        <div class="search-bar-shell">
          <input class="input-field" id="smart-search-input" type="text" placeholder="Search e.g. 'petrol', 'Find hospitals near me', 'Find Tata vehicle service centers nearby'...">
          <button class="btn btn-primary" id="smart-search-btn" type="button" data-cursor-label="Scan">Search Nearby</button>
          <button class="btn btn-secondary" id="clear-search-btn" type="button">Clear</button>
        </div>

        <div class="suggestions-row">
          <span style="font-family:var(--mono);font-size:10px;color:var(--muted);text-transform:uppercase;letter-spacing:0.08em;">Quick Scan:</span>
          <button class="suggestion-chip" data-suggest="petrol" type="button">Petrol Bunks</button>
          <button class="suggestion-chip" data-suggest="Find hospitals near me" type="button">Hospitals near me</button>
          <button class="suggestion-chip" data-suggest="Find petrol bunks within 5 km" type="button">Petrol within 5 km</button>
          <button class="suggestion-chip" data-suggest="Find Tata vehicle service centers nearby" type="button">Tata service centers</button>
          <button class="suggestion-chip" data-suggest="Find bike service centers" type="button">Bike service centers</button>
          <button class="suggestion-chip" data-suggest="Find pharmacies within 3 km" type="button">Pharmacies within 3 km</button>
          <button class="suggestion-chip" data-suggest="Find restaurants near my location" type="button">Restaurants nearby</button>
        </div>

        <div class="suggestions-row" id="recent-searches-row" style="display:none;">
          <span style="font-family:var(--mono);font-size:10px;color:var(--blue);text-transform:uppercase;letter-spacing:0.08em;">Recent:</span>
        </div>

        <div class="category-grid" id="category-grid"></div>
      </section>

      <div id="search-feedback-banner" style="margin-bottom:20px;display:none;"></div>

      <!-- WORKSPACE SPLIT: NEARBY RESULTS + INTERACTIVE GLOWING MAP -->
      <section class="workspace-split" id="explore-map-anchor" style="margin-bottom:24px;">

        <!-- Left: Results & Filters -->
        <div class="arch-panel" style="margin-bottom:0;" id="results-panel">
          <div class="section-header">
            <div>
              <h2 class="section-title">Nearby Results</h2>
              <p class="section-sub" id="results-count-sub">Search a category or keyword to illuminate glowing pins on the map.</p>
            </div>
            <div style="display:flex;gap:8px;flex-wrap:wrap;">
              <button class="btn btn-primary btn-sm" id="results-open-map-btn" type="button">View on Live Map</button>
              <button class="btn btn-secondary btn-sm" id="view-list-btn" type="button">List</button>
              <button class="btn btn-secondary btn-sm" id="view-grid-btn" type="button">Grid</button>
            </div>
          </div>

          <div class="filters-bar">
            <input class="input-field" id="filter-name-input" type="text" placeholder="Filter by name..." style="flex:1 1 150px;padding:7px 12px;font-size:12px;border-radius:999px;">
            <select class="filter-select" id="filter-sort">
              <option value="nearest">Nearest First</option>
              <option value="farthest">Farthest First</option>
            </select>
            <select class="filter-select" id="filter-max-dist">
              <option value="all">All Distances</option>
              <option value="1">≤ 1 km</option>
              <option value="3">≤ 3 km</option>
              <option value="5">≤ 5 km</option>
              <option value="10">≤ 10 km</option>
            </select>
            <button class="filter-toggle" id="filter-open-now" type="button">Open Now</button>
            <button class="filter-toggle" id="filter-has-phone" type="button">Phone</button>
            <button class="filter-toggle" id="filter-has-web" type="button">Website</button>
          </div>
          <div id="open-hours-note" style="display:none;font-size:11px;color:var(--muted);margin:-6px 0 12px;"></div>

          <div id="results-container">
            <div class="empty-state">
              <div style="font-family:var(--cond);font-size:24px;text-transform:uppercase;color:#fff;margin-bottom:6px;">Ready for Discovery</div>
              <div style="font-size:13px;">Detect your live GPS location (or set a manual location), then pick a card from the 3D Picture Shelf or search e.g. <strong>petrol</strong> above.</div>
            </div>
          </div>
        </div>
    </div>
  </section>

  <!-- ================= TAB 3: LIVE MAP & NAVIGATION ================= -->
  <section class="view-section" id="view-livemap">
    <div class="main-wrap chrome">
      <div class="arch-panel" style="padding:14px 18px;margin-bottom:18px;display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;">
        <span style="font-family:var(--mono);font-size:11px;color:var(--muted);text-transform:uppercase;letter-spacing:0.08em;">Quick Navigation · Glow on Map:</span>
        <div style="display:flex;gap:8px;flex-wrap:wrap;" id="map-quick-glow-bar">
          <button class="suggestion-chip" data-map-cat="petrol_bunks" type="button">⛽ Petrol Bunks</button>
          <button class="suggestion-chip" data-map-cat="hospitals" type="button">✚ Hospitals</button>
          <button class="suggestion-chip" data-map-cat="vehicle_service" type="button">🔧 Service Centers</button>
          <button class="suggestion-chip" data-map-cat="restaurants" type="button">🍽 Restaurants</button>
          <button class="suggestion-chip" data-map-cat="hotels" type="button">🏨 Hotels</button>
          <button class="suggestion-chip" data-map-cat="pharmacies" type="button">💊 Pharmacies</button>
          <button class="suggestion-chip" data-map-cat="atms" type="button">💳 ATMs</button>
          <button class="suggestion-chip" data-map-cat="banks" type="button">🏦 Banks</button>
          <button class="suggestion-chip" data-map-cat="police_stations" type="button">🛡 Police</button>
          <button class="suggestion-chip" data-map-cat="bus_stations" type="button">🚌 Bus</button>
          <button class="suggestion-chip" data-map-cat="railway_stations" type="button">🚆 Rail</button>
          <button class="suggestion-chip" data-map-cat="shopping_centers" type="button">🛍 Malls</button>
        </div>
      </div>

      <div id="explore-map-anchor">
        <!-- Live Map with Glowing Markers, Touch Preview & Click Navigation -->
        <div id="map-column">
          <div class="map-portal-shell" id="map-portal-shell">
            <div class="map-portal-toolbar">
              <div style="display:flex;align-items:center;gap:10px;">
                <span style="width:9px;height:9px;border-radius:50%;background:var(--blue);box-shadow:0 0 12px var(--blue);"></span>
                <strong style="font-family:var(--mono);font-size:11.5px;letter-spacing:0.06em;">LIVE MAP · TOUCH PIN TO PREVIEW · CLICK TO NAVIGATE</strong>
              </div>
              <div style="display:flex;gap:8px;flex-wrap:wrap;">
                <button class="btn btn-secondary btn-sm" id="map-recenter-btn" type="button">Recenter</button>
                <button class="btn btn-secondary btn-sm" id="map-cluster-btn" type="button">Cluster: Auto</button>
                <button class="btn btn-primary btn-sm" id="map-fullscreen-btn" type="button">Expand Portal</button>
              </div>
            </div>

            <div class="map-stage">
              <div id="leaflet-map"></div>

              <!-- Touch / Hover Navigation Preview HUD -->
              <div class="map-touch-preview" id="map-touch-preview">
                <div style="min-width:190px;flex:1;">
                  <div style="font-family:var(--mono);font-size:10px;color:var(--blue);text-transform:uppercase;letter-spacing:0.1em;" id="touch-prev-cat">NAVIGATION PREVIEW</div>
                  <div style="font-size:15px;font-weight:700;color:#fff;margin:2px 0;" id="touch-prev-name">--</div>
                  <div style="font-size:12px;color:var(--muted);" id="touch-prev-meta">Hover/tap to preview · Click marker to navigate</div>
                </div>
                <div style="display:flex;gap:8px;align-items:center;">
                  <button class="btn btn-primary btn-sm" id="touch-prev-nav-btn" type="button">Navigate Here</button>
                </div>
              </div>

              <!-- Fullscreen Live Navigation HUD -->
              <div class="nav-hud-overlay" id="nav-hud-overlay">
                <div class="nav-hud-panel">
                  <div class="nav-hud-label">YOUR DESTINATION</div>
                  <div class="nav-hud-dest" id="hud-dest-name">--</div>

                  <div class="nav-deviation-alert" id="nav-deviation-alert">
                    <span>Off-route detected (<span id="hud-dev-meters">0</span> m)</span>
                    <button class="btn btn-primary btn-sm" id="hud-recalc-btn" type="button">Recalculate</button>
                  </div>

                  <div class="nav-metrics-grid">
                    <div class="nav-metric">
                      <div class="telemetry-label">Distance Remaining</div>
                      <div class="telemetry-value mono" id="hud-dist-rem">--</div>
                    </div>
                    <div class="nav-metric">
                      <div class="telemetry-label">Estimated Arrival</div>
                      <div class="telemetry-value" id="hud-eta">--</div>
                    </div>
                    <div class="nav-metric">
                      <div class="telemetry-label">Current Location</div>
                      <div class="telemetry-value" id="hud-cur-loc" style="font-size:11px;">--</div>
                    </div>
                    <div class="nav-metric">
                      <div class="telemetry-label">Destination</div>
                      <div class="telemetry-value" id="hud-dest-addr" style="font-size:11px;">--</div>
                    </div>
                  </div>

                  <div style="display:flex;justify-content:space-between;font-family:var(--mono);font-size:10.5px;color:var(--muted);">
                    <span id="hud-gps-mode">GPS Watch: Standby</span>
                    <span id="hud-progress-pct">0%</span>
                  </div>
                  <div class="nav-progress-track"><div class="nav-progress-fill" id="hud-progress-fill"></div></div>

                  <div style="display:flex;gap:8px;flex-wrap:wrap;">
                    <button class="btn btn-secondary btn-sm" id="hud-recenter-btn" type="button">Recenter GPS</button>
                    <a class="btn btn-secondary btn-sm" id="hud-gmaps-link" href="#" target="_blank" rel="noopener noreferrer">Open Google Maps</a>
                    <button class="btn btn-danger btn-sm" id="hud-exit-nav-btn" type="button">Exit Navigation</button>
                  </div>
                </div>

                <div class="nav-steps-panel" id="nav-steps-panel" style="display:none;">
                  <div style="font-family:var(--mono);font-size:10px;letter-spacing:0.1em;text-transform:uppercase;color:var(--blue);margin-bottom:8px;">Route Steps (Visual)</div>
                  <div id="nav-steps-list"></div>
                </div>
              </div>
            </div>
          </div>

          <!-- Destination Preview Panel -->
          <div class="dest-preview-card" id="destination-preview-card">
            <div style="display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;">
              <div>
                <div style="font-family:var(--mono);font-size:10px;letter-spacing:0.12em;text-transform:uppercase;color:var(--blue);">Destination Selection</div>
                <h3 style="margin:4px 0 0;font-family:var(--cond);font-size:26px;font-weight:400;text-transform:uppercase;" id="dest-question-title">Where would you like to go?</h3>
              </div>
              <span class="badge" id="dest-status-badge">No destination selected</span>
            </div>

            <div id="dest-empty-msg" style="margin-top:10px;font-size:13px;color:var(--muted);">
              Hover/touch any glowing marker on the map to preview its route, or click a marker / Nearby category to auto-load the nearest destination route.
            </div>

            <div class="dest-quick-picks" id="dest-quick-picks" style="display:none;"></div>

            <div id="dest-details-body" style="display:none;margin-top:14px;">
              <div id="dest-telemetry-grid" style="display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;margin-bottom:14px;">
                <div class="telemetry-cell">
                  <div class="telemetry-label">Destination Name</div>
                  <div class="telemetry-value" id="prev-dest-name">--</div>
                </div>
                <div class="telemetry-cell">
                  <div class="telemetry-label">Route Distance &amp; ETA</div>
                  <div class="telemetry-value mono" id="prev-dest-eta">Calculating...</div>
                </div>
                <div class="telemetry-cell">
                  <div class="telemetry-label">Starting Location</div>
                  <div class="telemetry-value" id="prev-start-loc">--</div>
                </div>
                <div class="telemetry-cell">
                  <div class="telemetry-label">Destination Address</div>
                  <div class="telemetry-value" id="prev-dest-addr">--</div>
                </div>
              </div>

              <div style="display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;">
                <div class="mode-pills" id="travel-mode-pills">
                  <button class="mode-pill active" data-mode="driving" type="button">Driving</button>
                  <button class="mode-pill" data-mode="walking" type="button">Walking</button>
                  <button class="mode-pill" data-mode="cycling" type="button">Cycling</button>
                </div>
                <div class="dest-cta-row" style="display:flex;gap:10px;flex-wrap:wrap;">
                  <a class="btn btn-secondary" id="prev-gmaps-link" href="#" target="_blank" rel="noopener noreferrer">Google Maps</a>
                  <button class="btn btn-primary" id="start-navigation-btn" type="button" data-cursor-label="Navigate">START NAVIGATION</button>
                </div>
              </div>
              <div id="route-error-notice" style="display:none;margin-top:12px;"></div>
            </div>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- ================= TAB 4: NAVIGATION HISTORY ================= -->
  <section class="view-section" id="view-history">
    <div class="main-wrap chrome">
      <div class="arch-panel">
        <div class="section-header">
          <div>
            <h2 class="section-title">Search &amp; Navigation History</h2>
            <p class="section-sub">Stored locally in SQLite only when you explicitly enable history consent.</p>
          </div>
          <div style="display:flex;gap:10px;flex-wrap:wrap;">
            <button class="btn btn-secondary btn-sm" id="refresh-history-btn" type="button">Refresh</button>
            <button class="btn btn-danger btn-sm" id="clear-history-btn" type="button">Clear History</button>
          </div>
        </div>

        <div id="history-consent-banner" class="state-banner info" style="margin-bottom:16px;">
          <span>History saving is currently <strong id="history-consent-label">Disabled</strong> for privacy.</span>
          <button class="btn btn-primary btn-sm" id="toggle-consent-inline-btn" type="button">Enable History Saving</button>
        </div>

        <div id="history-list-container"></div>
      </div>
    </div>
  </section>

  <!-- ================= VIEW: SETTINGS ================= -->
  <section class="view-section" id="view-settings">
    <div class="main-wrap chrome">
      <div class="two-col-grid">
        <div class="arch-panel">
          <h2 class="section-title" style="margin-bottom:14px;">Navigation &amp; Privacy Settings</h2>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Save Search &amp; Navigation History</div>
              <div style="font-size:12px;color:var(--muted);">Opt-in local SQLite storage. Disabled by default.</div>
            </div>
            <label class="switch">
              <input type="checkbox" id="setting-history-consent">
              <span class="switch-slider"></span>
            </label>
          </div>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Dark Tactical Map Tiles</div>
              <div style="font-size:12px;color:var(--muted);">Applies dark HUD styling so glowing markers stand out clearly.</div>
            </div>
            <label class="switch">
              <input type="checkbox" id="setting-dark-tiles" checked>
              <span class="switch-slider"></span>
            </label>
          </div>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Auto-Recalculate Route on Deviation</div>
              <div style="font-size:12px;color:var(--muted);">Automatically re-queries OSRM when GPS moves &gt; 80 m off route.</div>
            </div>
            <label class="switch">
              <input type="checkbox" id="setting-auto-recalc">
              <span class="switch-slider"></span>
            </label>
          </div>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Reduced Motion Mode</div>
              <div style="font-size:12px;color:var(--muted);">Disables portal tilt, custom cursor, and heavy animations.</div>
            </div>
            <label class="switch">
              <input type="checkbox" id="setting-reduce-motion">
              <span class="switch-slider"></span>
            </label>
          </div>
        </div>

        <div class="arch-panel">
          <h2 class="section-title" style="margin-bottom:14px;">Preferences &amp; Defaults</h2>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Default Search Radius</div>
              <div style="font-size:12px;color:var(--muted);">Initial scan radius for Overpass queries.</div>
            </div>
            <select class="filter-select" id="setting-default-radius">
              <option value="1000">1 km</option>
              <option value="3000">3 km</option>
              <option value="5000" selected>5 km</option>
              <option value="10000">10 km</option>
              <option value="20000">20 km</option>
            </select>
          </div>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Default Travel Mode</div>
              <div style="font-size:12px;color:var(--muted);">Used when previewing and navigating routes.</div>
            </div>
            <select class="filter-select" id="setting-default-mode">
              <option value="driving">Driving</option>
              <option value="walking">Walking</option>
              <option value="cycling">Cycling</option>
            </select>
          </div>
          <div class="setting-row">
            <div>
              <div style="font-weight:600;font-size:14px;">Distance Display Unit</div>
              <div style="font-size:12px;color:var(--muted);">Metric (km/m) or Imperial (mi/ft).</div>
            </div>
            <select class="filter-select" id="setting-unit">
              <option value="metric">Metric (km / m)</option>
              <option value="imperial">Imperial (mi / ft)</option>
            </select>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- ================= VIEW: PROFILE & DIAGNOSTICS ================= -->
  <section class="view-section" id="view-profile">
    <div class="main-wrap chrome">
      <div class="two-col-grid">
        <div class="arch-panel">
          <h2 class="section-title" style="margin-bottom:10px;">Security, Privacy &amp; Geolocation</h2>
          <p class="section-sub" style="margin-bottom:16px;">How GEOINTEL protects your coordinates without hardcoded data.</p>
          <div class="telemetry-cell" style="margin-bottom:10px;">
            <div class="telemetry-label">Browser Origin Security Context</div>
            <div class="telemetry-value" id="diag-secure-context">Checking...</div>
          </div>
          <div class="telemetry-cell" style="margin-bottom:10px;">
            <div class="telemetry-label">Permission &amp; Privacy Guarantee</div>
            <div class="telemetry-value" style="font-weight:400;color:var(--muted);line-height:1.55;">
              Browser Geolocation requires HTTPS or <code style="color:var(--blue);">localhost / 127.0.0.1</code>.
              GEOINTEL requests GPS only when you click <strong>DETECT MY LIVE LOCATION</strong> or launch navigation, never tracks in the background, and saves history only with explicit consent.
            </div>
          </div>
          <div class="telemetry-cell">
            <div class="telemetry-label">Live Data Sources</div>
            <div class="telemetry-value" style="font-weight:400;color:var(--muted);line-height:1.55;">
              • OpenStreetMap Overpass API (Nearby POI discovery)<br>
              • OpenStreetMap Nominatim (Geocoding &amp; Reverse Geocoding)<br>
              • OSRM Routing API (Driving, Walking, Cycling routes)<br>
              • Google Maps Directions (External fallback link)
            </div>
          </div>
        </div>

        <div class="arch-panel">
          <h2 class="section-title" style="margin-bottom:10px;">Session Diagnostics</h2>
          <p class="section-sub" style="margin-bottom:16px;">Real telemetry observed in this session.</p>
          <div style="display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;">
            <div class="telemetry-cell">
              <div class="telemetry-label">Searches Run</div>
              <div class="telemetry-value mono" id="prof-searches-count">0</div>
            </div>
            <div class="telemetry-cell">
              <div class="telemetry-label">Saved History Rows</div>
              <div class="telemetry-value mono" id="prof-history-count">0</div>
            </div>
            <div class="telemetry-cell">
              <div class="telemetry-label">Active Coordinates</div>
              <div class="telemetry-value mono" id="prof-coords">None</div>
            </div>
            <div class="telemetry-cell">
              <div class="telemetry-label">Current Destination</div>
              <div class="telemetry-value" id="prof-dest">None</div>
            </div>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- INK-BLEED PICTURE DETAIL MODAL (VHS-ARCHIVE) -->
  <div class="vhs-detail" id="vhs-detail" role="dialog" aria-modal="true" aria-label="Nearby Category Detail">
    <button class="close" id="vhs-close" type="button">Close / ESC</button>
    <div class="dbrand">GEOINTEL · NEARBY ARCHIVE</div>
    <div class="txtcol">
      <span class="vhs-ln s"><span id="vhs-dS"></span></span>
      <h2><span class="vhs-ln"><span id="vhs-dT"></span></span></h2>
      <span class="vhs-ln meta"><span id="vhs-dM"></span></span>
      <p class="syn"><span class="vhs-ln"><span id="vhs-dP"></span></span></p>
      <span class="vhs-ln"><span><button class="btn btn-primary" id="vhs-watch-scan" type="button">Scan on Live Map &amp; Glow</button></span></span>
    </div>
    <div class="poster">
      <svg id="vhs-psvg" viewBox="0 0 474 900" preserveAspectRatio="xMidYMid meet" aria-hidden="true">
        <defs>
          <filter id="inkf" x="-30%" y="-30%" width="160%" height="160%">
            <feTurbulence type="fractalNoise" baseFrequency=".011" numOctaves="3" seed="7"/>
            <feDisplacementMap in="SourceGraphic" scale="120" xChannelSelector="R" yChannelSelector="G"/>
          </filter>
          <mask id="inkm" maskUnits="userSpaceOnUse" x="-200" y="-200" width="874" height="1300"><g filter="url(#inkf)" id="vhs-blobs"></g></mask>
        </defs>
        <clipPath id="pclip"><rect width="474" height="900"/></clipPath>
        <g clip-path="url(#pclip)"><image id="vhs-pimg" href="" x="0" y="0" width="474" height="900" preserveAspectRatio="none" mask="url(#inkm)"/></g>
      </svg>
    </div>
  </div>

  <!-- MOBILE BOTTOM APP DOCK -->
  <nav class="mobile-bottom-nav" id="mobile-bottom-nav" aria-label="Mobile Bottom Navigation">
    <button class="mobile-dock-btn active" data-view="dashboard" type="button"><span class="dock-ico">⌖</span><span>Home</span></button>
    <button class="mobile-dock-btn" data-view="nearby" type="button"><span class="dock-ico">◈</span><span>Nearby</span></button>
    <button class="mobile-dock-btn" data-view="livemap" type="button"><span class="dock-ico">🧭</span><span>Live Map</span></button>
    <button class="mobile-dock-btn" data-view="history" type="button"><span class="dock-ico">◷</span><span>History</span></button>
    <button class="mobile-dock-btn" data-view="settings" type="button"><span class="dock-ico">⚙</span><span>Settings</span></button>
  </nav>

</main>

<script src="https://unpkg.com/leaflet@1.9.4/dist/leaflet.js" crossorigin=""></script>
<script src="https://unpkg.com/leaflet.markercluster@1.5.3/dist/leaflet.markercluster.js" crossorigin=""></script>
<script src="https://cdn.jsdelivr.net/npm/chart.js@4.4.3/dist/chart.umd.min.js" crossorigin=""></script>
<script>
(() => {
  'use strict';

  /* =========================================================
     1. CATEGORIES & STATE
  ========================================================= */
  const CATEGORIES = [
    { key: 'hospitals',        label: 'Hospitals',               color: '#EF4444', icon: '✚' },
    { key: 'petrol_bunks',     label: 'Petrol Bunks',            color: '#F59E0B', icon: '⛽' },
    { key: 'vehicle_service',  label: 'Vehicle Service Centers', color: '#2F63FF', icon: '🔧' },
    { key: 'restaurants',      label: 'Restaurants',             color: '#22C55E', icon: '🍽' },
    { key: 'hotels',           label: 'Hotels',                  color: '#EC4899', icon: '🏨' },
    { key: 'pharmacies',       label: 'Pharmacies',              color: '#A855F7', icon: '💊' },
    { key: 'atms',             label: 'ATMs',                    color: '#00E5FF', icon: '💳' },
    { key: 'banks',            label: 'Banks',                   color: '#14B8A6', icon: '🏦' },
    { key: 'police_stations',  label: 'Police Stations',         color: '#6366F1', icon: '🛡' },
    { key: 'bus_stations',     label: 'Bus Stations',            color: '#EAB308', icon: '🚌' },
    { key: 'railway_stations', label: 'Railway Stations',        color: '#8B5CF6', icon: '🚆' },
    { key: 'shopping_centers', label: 'Shopping Centers',        color: '#F43F5E', icon: '🛍' }
  ];

  const DEFAULT_PREFS = {
    historyConsent: false,
    darkTiles: true,
    autoRecalc: false,
    reduceMotion: false,
    defaultRadius: 5000,
    defaultMode: 'driving',
    unit: 'metric'
  };

  const state = {
    userLat: null,
    userLon: null,
    accuracy: null,
    locationSource: 'standby',
    addressLabel: '',
    lastUpdated: null,
    watchId: null,
    selectedCategories: new Set(),
    radiusM: 5000,
    lastQuery: '',
    results: [],
    analytics: null,
    viewMode: 'list',
    selectedDest: null,
    touchedPreviewPlace: null,
    travelMode: 'driving',
    currentRoute: null,
    isNavigating: false,
    isFullscreen: false,
    clusteringMode: 'auto', // 'auto' | 'off'
    searchesCount: 0,
    recentSearches: [],
    prefs: loadPrefs(),
    filters: {
      name: '',
      sort: 'nearest',
      maxDistKm: 'all',
      openNow: false,
      hasPhone: false,
      hasWeb: false
    }
  };

  function loadPrefs() {
    try {
      const raw = localStorage.getItem('geointel_prefs_v1');
      return raw ? { ...DEFAULT_PREFS, ...JSON.parse(raw) } : { ...DEFAULT_PREFS };
    } catch { return { ...DEFAULT_PREFS }; }
  }
  function savePrefs() {
    try { localStorage.setItem('geointel_prefs_v1', JSON.stringify(state.prefs)); } catch {}
  }

  /* =========================================================
     2. PRELOADER & DOCKING LOGO
  ========================================================= */
  const preloader = document.getElementById('preloader');
  const preloaderCanvas = document.getElementById('preloader-canvas');
  const preloaderVal = document.getElementById('preloader-value');
  const preloaderCount = document.getElementById('preloader-count');
  const preloaderMeta = document.getElementById('preloader-meta');
  const preloaderCoords = document.getElementById('preloader-coords');
  const floatingLogo = document.getElementById('floating-logo');
  const skipPreloadBtn = document.getElementById('skip-preload-btn');
  const experienceEl = document.getElementById('experience');

  let preloadDone = false;
  let preloadRaf = 0;

  function drawPreloaderCanvas(progress) {
    if (!preloaderCanvas) return;
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const w = window.innerWidth;
    const h = window.innerHeight;
    if (preloaderCanvas.width !== Math.floor(w * dpr) || preloaderCanvas.height !== Math.floor(h * dpr)) {
      preloaderCanvas.width = Math.floor(w * dpr);
      preloaderCanvas.height = Math.floor(h * dpr);
    }
    const ctx = preloaderCanvas.getContext('2d');
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, w, h);

    const cx = w / 2;
    const cy = h / 2;
    ctx.strokeStyle = 'rgba(47, 99, 255, 0.14)';
    ctx.lineWidth = 1;
    const step = 48;
    const shift = (progress * 72) % step;
    for (let x = (cx % step) - step + shift; x < w; x += step) {
      ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, h); ctx.stroke();
    }
    for (let y = (cy % step) - step; y < h; y += step) {
      ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(w, y); ctx.stroke();
    }

    const maxR = Math.min(w, h) * 0.42;
    [0.26, 0.5, 0.74, 0.98].forEach((f, idx) => {
      ctx.beginPath();
      ctx.arc(cx, cy, maxR * f, 0, Math.PI * 2);
      ctx.strokeStyle = idx % 2 === 0 ? 'rgba(47, 99, 255, 0.34)' : 'rgba(255, 255, 255, 0.12)';
      ctx.setLineDash(idx === 1 ? [6, 6] : []);
      ctx.stroke();
    });
    ctx.setLineDash([]);

    const angle = progress * Math.PI * 4.5;
    const grad = ctx.createRadialGradient(cx, cy, 10, cx, cy, maxR);
    grad.addColorStop(0, 'rgba(47, 99, 255, 0.38)');
    grad.addColorStop(1, 'rgba(47, 99, 255, 0)');
    ctx.save();
    ctx.beginPath();
    ctx.moveTo(cx, cy);
    ctx.arc(cx, cy, maxR, angle - 0.55, angle);
    ctx.closePath();
    ctx.fillStyle = grad;
    ctx.fill();
    ctx.restore();
  }

  function finishPreloader() {
    if (preloadDone) return;
    preloadDone = true;
    cancelAnimationFrame(preloadRaf);

    preloaderVal.textContent = '100';
    preloaderCount.classList.add('is-leaving');
    preloaderMeta.classList.add('is-leaving');
    floatingLogo.classList.add('is-docked');
    preloader.classList.add('is-background');
    document.body.classList.add('preload-complete', 'intro-ready');

    experienceEl.classList.remove('content-revealing');
    void experienceEl.offsetWidth;
    experienceEl.classList.add('content-revealing');

    setTimeout(() => {
      preloaderCount.remove();
      preloaderMeta.remove();
    }, 760);

    setTimeout(() => {
      document.body.classList.add('logo-settled');
      floatingLogo.classList.add('is-settled');
    }, 1820);
  }

  function startPreloader() {
    const prefersReduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches || state.prefs.reduceMotion;
    if (prefersReduced) { finishPreloader(); return; }
    const duration = 2400;
    const start = performance.now();
    const tick = (now) => {
      if (preloadDone) return;
      const p = Math.min(1, (now - start) / duration);
      const eased = p < 0.5 ? 4 * p * p * p : 1 - Math.pow(-2 * p + 2, 3) / 2;
      preloaderVal.textContent = String(Math.round(eased * 100));
      preloaderCoords.textContent = `LOCKING TELEMETRY // ${(12.97 * eased).toFixed(4)}° N , ${(77.59 * eased).toFixed(4)}° E`;
      drawPreloaderCanvas(p);
      if (p < 1) preloadRaf = requestAnimationFrame(tick);
      else finishPreloader();
    };
    preloadRaf = requestAnimationFrame(tick);
  }
  skipPreloadBtn.addEventListener('click', finishPreloader);

  /* =========================================================
     3. CUSTOM CURSOR + SCROLL WATERMARK PARALLAX
  ========================================================= */
  const customCursor = document.getElementById('custom-cursor');
  const cursorDot = customCursor.querySelector('.cursor-dot');
  const cursorOrbit = customCursor.querySelector('.cursor-orbit');
  const cursorLabelEl = document.getElementById('cursor-label');
  const giantWatermark = document.getElementById('giant-watermark');

  let mouseX = window.innerWidth / 2;
  let mouseY = window.innerHeight / 2;
  let orbitX = mouseX;
  let orbitY = mouseY;

  window.addEventListener('scroll', () => {
    if (giantWatermark) {
      giantWatermark.style.setProperty('--gx', `${-(window.scrollY * 0.45)}px`);
    }
  }, { passive: true });

  if (window.matchMedia('(pointer: fine)').matches && !state.prefs.reduceMotion && !window.matchMedia('(prefers-reduced-motion: reduce)').matches) {
    document.body.classList.add('custom-cursor-active');
    window.addEventListener('pointermove', (e) => {
      mouseX = e.clientX;
      mouseY = e.clientY;
      customCursor.classList.add('is-visible');
      cursorDot.style.transform = `translate3d(${mouseX}px, ${mouseY}px, 0) translate(-50%, -50%)`;

      const inMap = e.target && e.target.closest && e.target.closest('#leaflet-map');
      customCursor.classList.toggle('is-map-hover', Boolean(inMap));

      const hoverTarget = e.target && e.target.closest && e.target.closest('[data-cursor-label], .portal, .cat-card, .btn-primary');
      if (hoverTarget && !inMap) {
        cursorLabelEl.textContent = hoverTarget.getAttribute('data-cursor-label') || 'Select';
        customCursor.classList.add('is-enter');
      } else {
        customCursor.classList.remove('is-enter');
      }
    });
    document.addEventListener('mouseleave', () => customCursor.classList.remove('is-visible'));

    (function cursorLoop() {
      orbitX += (mouseX - orbitX) * 0.2;
      orbitY += (mouseY - orbitY) * 0.2;
      cursorOrbit.style.transform = `translate3d(${orbitX}px, ${orbitY}px, 0) translate(-50%, -50%)`;
      cursorLabelEl.style.transform = `translate3d(${orbitX}px, ${orbitY}px, 0) translate(-50%, 0)`;
      requestAnimationFrame(cursorLoop);
    })();
  }

  /* =========================================================
     4. FAKE-3D PORTAL CANVAS & EXPANSION ENGINE
  ========================================================= */
  const portalBtn = document.getElementById('portal');
  const portalInnerCanvas = document.getElementById('portal-inner-canvas');
  const portalCanvas = document.getElementById('portal-canvas');
  const portalCtx = portalCanvas.getContext('2d');
  const portalInnerCtx = portalInnerCanvas.getContext('2d');
  const locationCardEl = document.getElementById('location-card');

  let portalTargetX = 0, portalTargetY = 0, portalRotX = 0, portalRotY = 0;
  let portalBusy = false, portalExpansion = 0;

  function easeInOutCubic(t) {
    return t < 0.5 ? 4 * t * t * t : 1 - Math.pow(-2 * t + 2, 3) / 2;
  }

  function animateValue(setter, duration) {
    return new Promise((resolve) => {
      const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches || state.prefs.reduceMotion;
      if (reduced || duration <= 0) { setter(1); resolve(); return; }
      const start = performance.now();
      const step = (now) => {
        const t = Math.min(1, (now - start) / duration);
        setter(easeInOutCubic(t));
        if (t < 1) requestAnimationFrame(step);
        else resolve();
      };
      requestAnimationFrame(step);
    });
  }

  function roundedRectPoints(w, h, r) {
    const cr = Math.min(r, w / 2, h / 2);
    const pts = [];
    const corners = [
      [w / 2 - cr, -h / 2 + cr, -Math.PI / 2, 0],
      [w / 2 - cr, h / 2 - cr, 0, Math.PI / 2],
      [-w / 2 + cr, h / 2 - cr, Math.PI / 2, Math.PI],
      [-w / 2 + cr, -h / 2 + cr, Math.PI, Math.PI * 1.5]
    ];
    for (const [cx, cy, a0, a1] of corners) {
      for (let i = 0; i <= 10; i++) {
        const a = a0 + ((a1 - a0) * i) / 10;
        pts.push([cx + Math.cos(a) * cr, cy + Math.sin(a) * cr]);
      }
    }
    return pts;
  }

  function projectPoint(x, y, cx, cy, rx, ry) {
    const ax = (rx * Math.PI) / 180;
    const ay = (ry * Math.PI) / 180;
    const xx = x * Math.cos(ay);
    const yy = y * Math.cos(ax);
    const z = x * Math.sin(ay) - y * Math.sin(ax);
    const p = 850 / (850 + z);
    return [cx + xx * p, cy + yy * p];
  }

  function paintTacticalPortalScene(ctx, width, height, timeSec, offsetX, offsetY) {
    ctx.fillStyle = '#111111';
    ctx.fillRect(0, 0, width, height);

    const cx = width / 2 + offsetX * 0.4;
    const cy = height / 2 + offsetY * 0.4;

    const bgGrad = ctx.createRadialGradient(cx, cy, 8, cx, cy, Math.max(width, height) * 0.65);
    bgGrad.addColorStop(0, 'rgba(47, 99, 255, 0.28)');
    bgGrad.addColorStop(0.55, 'rgba(47, 99, 255, 0.08)');
    bgGrad.addColorStop(1, 'rgba(17, 17, 17, 1)');
    ctx.fillStyle = bgGrad;
    ctx.fillRect(0, 0, width, height);

    ctx.strokeStyle = 'rgba(255, 255, 255, 0.07)';
    ctx.lineWidth = 1;
    const gridGap = 32;
    for (let x = (cx % gridGap) - gridGap; x < width; x += gridGap) {
      ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, height); ctx.stroke();
    }
    for (let y = (cy % gridGap) - gridGap; y < height; y += gridGap) {
      ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(width, y); ctx.stroke();
    }

    const ringBase = Math.min(width, height) * 0.34;
    [0.45, 0.78, 1.12].forEach((m, idx) => {
      ctx.beginPath();
      ctx.arc(cx, cy, ringBase * m, 0, Math.PI * 2);
      ctx.strokeStyle = idx === 1 ? 'rgba(47, 99, 255, 0.45)' : 'rgba(255, 255, 255, 0.16)';
      ctx.stroke();
    });

    const sweepAngle = timeSec * 1.1;
    ctx.beginPath();
    ctx.moveTo(cx, cy);
    ctx.arc(cx, cy, ringBase * 1.12, sweepAngle - 0.55, sweepAngle);
    ctx.closePath();
    ctx.fillStyle = 'rgba(47, 99, 255, 0.22)';
    ctx.fill();

    if (state.userLat !== null && state.results.length > 0) {
      state.results.slice(0, 18).forEach((p) => {
        const dx = (p.longitude - state.userLon) * 3200;
        const dy = -(p.latitude - state.userLat) * 3200;
        const px = cx + Math.max(-ringBase * 1.2, Math.min(ringBase * 1.2, dx));
        const py = cy + Math.max(-ringBase * 1.2, Math.min(ringBase * 1.2, dy));
        ctx.beginPath();
        ctx.arc(px, py, 6, 0, Math.PI * 2);
        ctx.fillStyle = (p.color || '#2F63FF') + '44';
        ctx.fill();
        ctx.beginPath();
        ctx.arc(px, py, 3, 0, Math.PI * 2);
        ctx.fillStyle = p.color || '#2F63FF';
        ctx.fill();
      });
    }

    const pulse = (Math.sin(timeSec * 3.5) + 1) * 0.5;
    ctx.beginPath();
    ctx.arc(cx, cy, 8 + pulse * 10, 0, Math.PI * 2);
    ctx.strokeStyle = `rgba(47, 99, 255, ${0.7 - pulse * 0.5})`;
    ctx.lineWidth = 2;
    ctx.stroke();

    ctx.beginPath();
    ctx.arc(cx, cy, 4.5, 0, Math.PI * 2);
    ctx.fillStyle = '#FFFFFF';
    ctx.fill();
  }

  function resizePortalCanvases() {
    const d = Math.min(window.devicePixelRatio || 1, 2);
    portalCanvas.width = Math.floor(window.innerWidth * d);
    portalCanvas.height = Math.floor(window.innerHeight * d);
    portalCtx.setTransform(d, 0, 0, d, 0, 0);

    const rect = portalBtn.getBoundingClientRect();
    if (rect.width > 0 && rect.height > 0) {
      portalInnerCanvas.width = Math.floor(rect.width * d);
      portalInnerCanvas.height = Math.floor(rect.height * d);
      portalInnerCtx.setTransform(d, 0, 0, d, 0, 0);
    }
  }
  window.addEventListener('resize', resizePortalCanvases);

  window.addEventListener('pointermove', (e) => {
    if (portalBusy || state.isFullscreen) return;
    if (e.target && e.target.closest && e.target.closest('#leaflet-map')) return;
    portalTargetY = (e.clientX / window.innerWidth - 0.5) * 37.4;
    portalTargetX = (e.clientY / window.innerHeight - 0.5) * -33;

    if (!state.prefs.reduceMotion && locationCardEl && window.innerWidth > 900) {
      const lx = (e.clientX / window.innerWidth - 0.5) * 4;
      const ly = (e.clientY / window.innerHeight - 0.5) * -3;
      locationCardEl.style.transform = `perspective(1200px) rotateX(${ly.toFixed(2)}deg) rotateY(${lx.toFixed(2)}deg)`;
    }
  });
  document.addEventListener('pointerleave', () => {
    portalTargetX = 0; portalTargetY = 0;
    if (locationCardEl) locationCardEl.style.transform = '';
  });

  let lastPortalTick = performance.now();
  (function portalLoop(now) {
    const dt = Math.min(40, now - lastPortalTick);
    lastPortalTick = now;
    const lerp = Math.min(1, dt * 0.009);
    portalRotX += (portalTargetX - portalRotX) * lerp;
    portalRotY += (portalTargetY - portalRotY) * lerp;

    const rect = portalBtn.getBoundingClientRect();
    if (rect.width > 10 && !state.isFullscreen) {
      if (portalInnerCanvas.width !== Math.floor(rect.width * Math.min(window.devicePixelRatio || 1, 2))) {
        resizePortalCanvases();
      }
      if (!state.prefs.reduceMotion) {
        portalBtn.style.transform = `perspective(850px) rotateX(${(portalRotX * 0.4).toFixed(2)}deg) rotateY(${(portalRotY * 0.4).toFixed(2)}deg)`;
      }
      paintTacticalPortalScene(portalInnerCtx, rect.width, rect.height, now * 0.001, -portalRotY * 1.4, portalRotX * 1.4);
    }

    if (portalBusy) {
      const wView = window.innerWidth, hView = window.innerHeight;
      portalCtx.clearRect(0, 0, wView, hView);
      const mapActive = document.getElementById('view-livemap').classList.contains('is-active');
      const anchorEl = mapActive ? document.getElementById('map-portal-shell') : portalBtn;
      const rBounds = anchorEl.getBoundingClientRect();
      const startCx = rBounds.width > 10 ? rBounds.left + rBounds.width / 2 : wView / 2;
      const startCy = rBounds.height > 10 ? rBounds.top + rBounds.height / 2 : hView / 2;
      const startW = rBounds.width > 10 ? rBounds.width : 300;
      const startH = rBounds.height > 10 ? rBounds.height : 320;

      const e = portalExpansion;
      const cx = startCx + (wView / 2 - startCx) * e;
      const cy = startCy + (hView / 2 - startCy) * e;
      const curW = startW + (wView - startW) * e;
      const curH = startH + (hView - startH) * e;
      const curR = (mapActive ? 20 : 54) * (1 - e);
      const rx = portalRotX * (1 - e);
      const ry = portalRotY * (1 - e);

      const pts = roundedRectPoints(curW, curH, curR);
      portalCtx.save();
      portalCtx.beginPath();
      pts.forEach(([x, y], i) => {
        const [sx, sy] = projectPoint(x, y, cx, cy, rx, ry);
        if (i === 0) portalCtx.moveTo(sx, sy); else portalCtx.lineTo(sx, sy);
      });
      portalCtx.closePath();
      portalCtx.clip();
      paintTacticalPortalScene(portalCtx, wView, hView, now * 0.001, 0, 0);
      portalCtx.restore();

      portalCtx.beginPath();
      pts.forEach(([x, y], i) => {
        const [sx, sy] = projectPoint(x, y, cx, cy, rx, ry);
        if (i === 0) portalCtx.moveTo(sx, sy); else portalCtx.lineTo(sx, sy);
      });
      portalCtx.closePath();
      portalCtx.strokeStyle = `rgba(47, 99, 255, ${(1 - e) * 0.9})`;
      portalCtx.lineWidth = 2;
      portalCtx.stroke();
    }
    requestAnimationFrame(portalLoop);
  })(performance.now());

  async function launchFullscreenPortal(enterNavigationMode = false) {
    if (portalBusy) return;
    portalBusy = true;
    portalTargetX = 0; portalTargetY = 0; portalExpansion = 0;
    resizePortalCanvases();

    portalCanvas.classList.add('is-active');
    experienceEl.classList.add('is-transitioning');

    await animateValue((v) => { portalExpansion = v; }, 880);

    state.isFullscreen = true;
    switchView('livemap', false);
    document.body.classList.add('map-fullscreen-active');
    const shell = document.getElementById('map-portal-shell');
    shell.classList.add('is-fullscreen');
    if (enterNavigationMode) {
      shell.classList.add('is-navigating');
      state.isNavigating = true;
    }
    document.getElementById('map-fullscreen-btn').textContent = 'Exit Fullscreen';
    experienceEl.classList.remove('is-transitioning');

    const syncFullscreenMap = () => {
      if (!leafletMap) return;
      leafletMap.invalidateSize(true);
      if (enterNavigationMode && state.currentRoute && state.currentRoute.coordinates.length) {
        leafletMap.flyToBounds(state.currentRoute.coordinates, { padding: [70, 70], duration: 0.9 });
      } else if (state.results.length > 0) {
        const pts = state.results.map((p) => [p.latitude, p.longitude]);
        if (state.userLat !== null) pts.push([state.userLat, state.userLon]);
        leafletMap.flyToBounds(pts, { padding: [60, 60], maxZoom: 15, duration: 0.8 });
      } else if (state.userLat !== null) {
        leafletMap.flyTo([state.userLat, state.userLon], 15, { duration: 0.8 });
      }
    };
    requestAnimationFrame(() => {
      syncFullscreenMap();
      setTimeout(syncFullscreenMap, 120);
    });

    portalCanvas.classList.remove('is-active');
    setTimeout(() => { portalBusy = false; portalExpansion = 0; }, 220);
  }

  function exitFullscreenPortal() {
    const shell = document.getElementById('map-portal-shell');
    shell.classList.remove('is-fullscreen', 'is-navigating');
    document.body.classList.remove('map-fullscreen-active');
    state.isFullscreen = false;
    state.isNavigating = false;
    document.getElementById('map-fullscreen-btn').textContent = 'Expand Portal';
    stopRouteWatchIfNotNeeded();
    if (leafletMap) setTimeout(() => leafletMap.invalidateSize(true), 80);
  }

  window.addEventListener('keydown', (e) => {
    if (e.key === 'Escape' && state.isFullscreen) exitFullscreenPortal();
  });

  portalBtn.addEventListener('click', () => {
    if (state.selectedDest && state.currentRoute) startLiveNavigation();
    else launchFullscreenPortal(false);
  });

  /* =========================================================
     5. NAVIGATION TABS
  ========================================================= */
  function switchView(viewName, scrollTop = true) {
    state.activeView = viewName;
    document.querySelectorAll('.nav-link, .mobile-dock-btn').forEach((btn) => {
      btn.classList.toggle('active', btn.dataset.view === viewName);
    });
    document.getElementById('mobile-drawer').classList.remove('is-open');

    document.querySelectorAll('.view-section').forEach((sec) => {
      sec.classList.toggle('is-active', sec.id === `view-${viewName}`);
    });

    if (scrollTop) window.scrollTo({ top: 0, behavior: 'smooth' });

    if (viewName === 'nearby') {
      setTimeout(() => { window.dispatchEvent(new Event('resize')); }, 50);
    } else if (viewName === 'livemap') {
      setTimeout(() => {
        if (leafletMap && !state.isFullscreen) {
          leafletMap.invalidateSize();
          const filtered = getFilteredResults();
          if (filtered.length > 0) {
            const pts = filtered.map((p) => [p.latitude, p.longitude]);
            if (state.userLat !== null) pts.push([state.userLat, state.userLon]);
            leafletMap.flyToBounds(pts, { padding: [52, 52], maxZoom: 15, duration: 0.7 });
          } else if (state.userLat !== null) {
            leafletMap.flyTo([state.userLat, state.userLon], 14, { duration: 0.7 });
          }
        }
      }, 60);
    } else if (viewName === 'history') {
      loadHistory();
    } else if (viewName === 'profile') {
      refreshProfileDiagnostics();
    }
  }

  document.querySelectorAll('[data-view]').forEach((btn) => {
    btn.addEventListener('click', () => switchView(btn.dataset.view));
  });
  document.querySelectorAll('[data-view-link]').forEach((a) => {
    a.addEventListener('click', (e) => { e.preventDefault(); switchView(a.dataset.viewLink); });
  });
  document.getElementById('mobile-menu-btn').addEventListener('click', () => {
    document.getElementById('mobile-drawer').classList.toggle('is-open');
  });
  document.getElementById('header-gps-cta').addEventListener('click', () => {
    switchView('dashboard');
    detectMyLiveLocation();
  });
  document.getElementById('results-open-map-btn').addEventListener('click', () => {
    switchView('livemap');
  });
  function syncQuickGlowBar(extraCats = []) {
    const activeSet = new Set([...state.selectedCategories, ...(extraCats || [])]);
    document.querySelectorAll('#map-quick-glow-bar [data-map-cat]').forEach((btn) => {
      btn.classList.toggle('active', activeSet.has(btn.dataset.mapCat));
    });
    const firstKey = Array.from(activeSet)[0];
    if (firstKey && typeof window.syncNearbyShelfCategory === 'function') {
      window.syncNearbyShelfCategory(firstKey);
    }
  }

  document.querySelectorAll('#map-quick-glow-bar [data-map-cat]').forEach((btn) => {
    btn.addEventListener('click', () => {
      state.selectedCategories.clear();
      state.selectedCategories.add(btn.dataset.mapCat);
      document.getElementById('smart-search-input').value = '';
      renderCategories();
      syncQuickGlowBar();
      executeNearbySearch(true);
    });
  });

  /* =========================================================
     6. LEAFLET LIVE MAP + GLOWING SEARCH MARKERS + TOUCH PREVIEW
  ========================================================= */
  let leafletMap = null;
  let userMarker = null;
  let accuracyCircle = null;
  let poiLayerGroup = null;
  let routeBaseLine = null;
  let routeFlowLine = null;
  let routeAnimRaf = 0;
  const markerById = new Map();
  let hoverRouteDebounce = null;

  function initMap() {
    leafletMap = L.map('leaflet-map', { center: [20.5937, 78.9629], zoom: 4, zoomControl: true, tapTolerance: 22 });
    L.tileLayer('https://{s}.tile.openstreetmap.org/{z}/{x}/{y}.png', {
      maxZoom: 19,
      attribution: '&copy; OpenStreetMap contributors'
    }).addTo(leafletMap);

    poiLayerGroup = L.layerGroup().addTo(leafletMap);
    leafletMap.on('click', (e) => {
      if (state.userLat === null || e.originalEvent.shiftKey) {
        setReferenceLocation(e.latlng.lat, e.latlng.lng, null, 'manual');
      }
    });
  }

  function updateUserMapBeacon(lat, lon, accuracy) {
    if (!leafletMap) return;
    const beaconIcon = L.divIcon({
      className: '',
      html: '<div class="user-beacon"><div class="user-beacon-pulse"></div><div class="user-beacon-core"></div></div>',
      iconSize: [26, 26],
      iconAnchor: [13, 13]
    });

    if (!userMarker) {
      userMarker = L.marker([lat, lon], { icon: beaconIcon, zIndexOffset: 900 }).addTo(leafletMap);
      userMarker.bindPopup('<strong>Your Current Location</strong>');
    } else {
      userMarker.setLatLng([lat, lon]);
    }

    if (accuracy && accuracy > 0) {
      if (!accuracyCircle) {
        accuracyCircle = L.circle([lat, lon], {
          radius: accuracy, color: '#2F63FF', fillColor: '#2F63FF', fillOpacity: 0.12, weight: 1
        }).addTo(leafletMap);
      } else {
        accuracyCircle.setLatLng([lat, lon]);
        accuracyCircle.setRadius(accuracy);
      }
    } else if (accuracyCircle) {
      leafletMap.removeLayer(accuracyCircle);
      accuracyCircle = null;
    }
  }

  function rebuildPoiLayer(placesCount) {
    if (!leafletMap) return;
    if (poiLayerGroup) leafletMap.removeLayer(poiLayerGroup);
    const shouldCluster = state.clusteringMode === 'auto' && placesCount > 45 && L.markerClusterGroup;
    poiLayerGroup = shouldCluster
      ? L.markerClusterGroup({ maxClusterRadius: 42 })
      : L.layerGroup();
    leafletMap.addLayer(poiLayerGroup);
  }

  async function previewNavigationForPlace(place, drawPreviewLine = true) {
    state.touchedPreviewPlace = place;
    const box = document.getElementById('map-touch-preview');
    document.getElementById('touch-prev-cat').textContent = `${place.category_label} · TOUCH PREVIEW`;
    document.getElementById('touch-prev-name').textContent = place.name;
    document.getElementById('touch-prev-meta').textContent =
      `${formatDistance(place.distance_m)} away · ${place.address || 'Click marker to navigate from your location'}`;
    box.classList.add('is-visible');

    markerById.forEach((m, id) => {
      const el = m.getElement()?.querySelector('.poi-glow-wrap');
      if (el) el.classList.toggle('is-hovered', id === place.id);
    });

    if (drawPreviewLine && state.userLat !== null) {
      clearTimeout(hoverRouteDebounce);
      hoverRouteDebounce = setTimeout(async () => {
        try {
          const params = new URLSearchParams({
            start_lat: String(state.userLat),
            start_lon: String(state.userLon),
            end_lat: String(place.latitude),
            end_lon: String(place.longitude),
            mode: state.travelMode
          });
          const res = await fetch(`/api/route?${params.toString()}`);
          if (res.ok) {
            const data = await res.json();
            if (state.touchedPreviewPlace && state.touchedPreviewPlace.id === place.id) {
              document.getElementById('touch-prev-meta').textContent =
                `Route: ${formatDistance(data.distance_m)} (${formatDuration(data.duration_s)}) · Click marker to start navigation`;
              drawAnimatedRoute(data.coordinates);
            }
          }
        } catch {}
      }, 140);
    }
  }

  document.getElementById('touch-prev-nav-btn').addEventListener('click', () => {
    if (state.touchedPreviewPlace) {
      navigateDirectlyToPlace(state.touchedPreviewPlace);
    }
  });

  async function navigateDirectlyToPlace(place) {
    switchView('livemap', false);
    await selectDestination(place, false);
    if (state.userLat === null) {
      switchView('dashboard');
      showLocBanner('warn', 'Detecting your GPS location first to navigate...');
      detectMyLiveLocation();
      return;
    }
    startLiveNavigation();
  }

  function renderMapMarkers(places) {
    if (!leafletMap) return;
    rebuildPoiLayer(places.length);
    markerById.clear();

    const shell = document.getElementById('map-portal-shell');
    shell.classList.toggle('has-glow-results', places.length > 0);

    const bounds = [];
    if (state.userLat !== null) bounds.push([state.userLat, state.userLon]);

    places.forEach((p) => {
      const catCfg = CATEGORIES.find((c) => c.key === p.category);
      const color = p.color || (catCfg ? catCfg.color : '#2F63FF');
      const glyph = catCfg ? catCfg.icon : '★';
      const isActive = state.selectedDest && state.selectedDest.id === p.id;

      const markerIcon = L.divIcon({
        className: '',
        html: `
          <div class="poi-glow-wrap${isActive ? ' is-active' : ''}" style="--poi-color:${color};">
            <div class="poi-glow-halo"></div>
            <div class="poi-glow-ring"></div>
            <div class="poi-marker-core"><span>${glyph}</span></div>
          </div>
        `,
        iconSize: [36, 36],
        iconAnchor: [18, 34],
        popupAnchor: [0, -32]
      });

      const marker = L.marker([p.latitude, p.longitude], { icon: markerIcon, zIndexOffset: 600 });
      marker.bindTooltip(`${escapeHtml(p.name)} (${formatDistance(p.distance_m)})`, { direction: 'top', offset: [0, -34] });
      markerById.set(p.id, marker);

      // Hover / touch shows live route preview immediately
      marker.on('mouseover', () => {
        if (!state.isNavigating) previewNavigationForPlace(p, true);
      });

      // Click navigates directly from user's location to this marker (on touch devices: 1st tap previews, 2nd tap navigates)
      marker.on('click', () => {
        const isTouchOnly = window.matchMedia('(pointer: coarse)').matches || (navigator.maxTouchPoints > 0 && !window.matchMedia('(pointer: fine)').matches);
        if (isTouchOnly && (!state.touchedPreviewPlace || state.touchedPreviewPlace.id !== p.id)) {
          previewNavigationForPlace(p, true);
          selectDestination(p, false);
        } else {
          navigateDirectlyToPlace(p);
        }
      });

      poiLayerGroup.addLayer(marker);
      bounds.push([p.latitude, p.longitude]);
    });

    leafletMap.invalidateSize();
    if (bounds.length > 1 && !state.isNavigating) {
      leafletMap.flyToBounds(bounds, { padding: [52, 52], maxZoom: 15, duration: 0.9 });
    } else if (bounds.length === 1 && !state.isNavigating) {
      leafletMap.flyTo(bounds[0], 15, { duration: 0.8 });
    }
  }

  function clearRouteLines() {
    cancelAnimationFrame(routeAnimRaf);
    if (routeBaseLine && leafletMap) { leafletMap.removeLayer(routeBaseLine); routeBaseLine = null; }
    if (routeFlowLine && leafletMap) { leafletMap.removeLayer(routeFlowLine); routeFlowLine = null; }
  }

  function drawAnimatedRoute(coords) {
    clearRouteLines();
    if (!leafletMap || !coords || coords.length < 2) return;

    routeBaseLine = L.polyline([], { color: '#2F63FF', weight: 8, opacity: 0.45 }).addTo(leafletMap);
    routeFlowLine = L.polyline([], { color: '#00E5FF', weight: 4, opacity: 0.98, dashArray: '10 10' }).addTo(leafletMap);

    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches || state.prefs.reduceMotion;
    if (reduced) {
      routeBaseLine.setLatLngs(coords);
      routeFlowLine.setLatLngs(coords);
      return;
    }

    const duration = 700;
    const start = performance.now();
    const step = (now) => {
      const t = Math.min(1, (now - start) / duration);
      const count = Math.max(2, Math.floor(easeInOutCubic(t) * coords.length));
      const slice = coords.slice(0, count);
      routeBaseLine.setLatLngs(slice);
      routeFlowLine.setLatLngs(slice);
      if (t < 1) routeAnimRaf = requestAnimationFrame(step);
      else { routeBaseLine.setLatLngs(coords); routeFlowLine.setLatLngs(coords); }
    };
    routeAnimRaf = requestAnimationFrame(step);
  }

  /* =========================================================
     7. REAL GEOLOCATION + REVERSE GEOCODE + MANUAL SEARCH
  ========================================================= */
  const radarRing = document.getElementById('gps-radar-ring');
  const locStatusBanner = document.getElementById('loc-status-banner');

  function showLocBanner(type, message) {
    locStatusBanner.className = `state-banner light-${type}`;
    locStatusBanner.innerHTML = `<span>${message}</span>`;
    locStatusBanner.style.display = 'flex';
  }

  async function setReferenceLocation(lat, lon, accuracy, source) {
    state.userLat = lat;
    state.userLon = lon;
    state.accuracy = accuracy;
    state.locationSource = source;
    state.lastUpdated = new Date();

    document.getElementById('loc-lat').textContent = lat.toFixed(6) + '°';
    document.getElementById('loc-lon').textContent = lon.toFixed(6) + '°';
    document.getElementById('loc-acc').textContent = accuracy ? `±${Math.round(accuracy)} m` : 'Manual Pin';
    document.getElementById('loc-status').textContent = source === 'gps' ? 'Live GPS Locked' : 'Manual Location Set';
    document.getElementById('loc-updated').textContent = state.lastUpdated.toLocaleTimeString();
    document.getElementById('portal-coord-chip').textContent = `${lat.toFixed(3)}°, ${lon.toFixed(3)}°`;
    document.getElementById('portal-hud-pill').textContent = source === 'gps' ? 'LIVE GPS LOCKED' : 'MANUAL LOCATION';
    document.getElementById('speed-readout').textContent = `GPS TELEMETRY // ${lat.toFixed(4)}° N · ${lon.toFixed(4)}° E`;

    const pill = document.getElementById('header-gps-pill');
    pill.className = `gps-status-chip ${source === 'gps' ? 'is-live' : 'is-manual'}`;

    updateUserMapBeacon(lat, lon, accuracy);
    if (leafletMap && !state.isNavigating) leafletMap.flyTo([lat, lon], 14, { duration: 0.9 });

    try {
      const res = await fetch(`/api/reverse-geocode?latitude=${encodeURIComponent(lat)}&longitude=${encodeURIComponent(lon)}`);
      const data = await res.json();
      const label = data.short_label || data.display_name || `${lat.toFixed(4)}, ${lon.toFixed(4)}`;
      state.addressLabel = label;
      document.getElementById('loc-address').textContent = label;
      document.getElementById('header-gps-text').textContent = label;
      if (state.isNavigating) document.getElementById('hud-cur-loc').textContent = label;
    } catch {
      const fallback = `${lat.toFixed(4)}°, ${lon.toFixed(4)}°`;
      state.addressLabel = fallback;
      document.getElementById('loc-address').textContent = fallback;
      document.getElementById('header-gps-text').textContent = fallback;
    }

    refreshProfileDiagnostics();
    if (state.selectedDest) updateDestinationPreviewRoute();
  }

  function startWatchPosition() {
    if (!navigator.geolocation || state.watchId !== null) return;
    document.getElementById('loc-watch-state').textContent = 'Active';
    state.watchId = navigator.geolocation.watchPosition(
      (pos) => onLiveGpsPosition(pos.coords.latitude, pos.coords.longitude, pos.coords.accuracy),
      (err) => { document.getElementById('loc-watch-state').textContent = `Paused (${err.message})`; },
      { enableHighAccuracy: true, maximumAge: 5000, timeout: 15000 }
    );
  }

  function stopRouteWatchIfNotNeeded() {
    if (state.watchId !== null && !state.isNavigating) {
      document.getElementById('loc-watch-state').textContent = 'Idle';
      navigator.geolocation.clearWatch(state.watchId);
      state.watchId = null;
    }
  }

  function detectMyLiveLocation() {
    if (!navigator.geolocation) {
      showLocBanner('error', 'Geolocation is not supported by your browser. Please use Manual Search below.');
      document.getElementById('manual-loc-bar').style.display = 'flex';
      return;
    }
    if (!window.isSecureContext) {
      showLocBanner('warn', 'Browser Geolocation requires HTTPS or localhost (127.0.0.1).');
    }

    radarRing.classList.add('is-scanning');
    document.getElementById('loc-status').textContent = 'Acquiring GPS...';
    locStatusBanner.style.display = 'none';

    navigator.geolocation.getCurrentPosition(
      async (pos) => {
        radarRing.classList.remove('is-scanning');
        await setReferenceLocation(pos.coords.latitude, pos.coords.longitude, pos.coords.accuracy, 'gps');
        showLocBanner('success', `GPS coordinates locked (±${Math.round(pos.coords.accuracy)} m accuracy).`);
        startWatchPosition();
        if (state.pendingSearchOpenMap) {
          state.pendingSearchOpenMap = false;
          executeNearbySearch(true);
        }
      },
      (err) => {
        radarRing.classList.remove('is-scanning');
        document.getElementById('header-gps-pill').className = 'gps-status-chip is-error';
        document.getElementById('header-gps-text').textContent = 'GPS Denied';
        document.getElementById('loc-status').textContent = 'Permission Denied';

        let reason = 'Unable to retrieve your location.';
        if (err.code === 1) reason = 'Location permission denied. Enable browser location permission or search manually below.';
        else if (err.code === 2) reason = 'GPS position is currently unavailable.';
        else if (err.code === 3) reason = 'Location request timed out. Retry or search manually.';

        showLocBanner('error', reason);
        document.getElementById('manual-loc-bar').style.display = 'flex';
      },
      { enableHighAccuracy: true, timeout: 14000, maximumAge: 0 }
    );
  }

  document.getElementById('detect-gps-btn').addEventListener('click', detectMyLiveLocation);
  document.getElementById('toggle-manual-loc-btn').addEventListener('click', () => {
    const bar = document.getElementById('manual-loc-bar');
    bar.style.display = bar.style.display === 'none' ? 'flex' : 'none';
  });

  async function runManualGeocode() {
    const q = document.getElementById('manual-loc-input').value.trim();
    const box = document.getElementById('manual-loc-results');
    if (q.length < 2) {
      box.innerHTML = '<div style="font-size:12px;color:#b45309;">Enter at least 2 characters.</div>';
      return;
    }
    box.innerHTML = '<div style="font-size:12px;color:#555;">Searching OpenStreetMap Nominatim...</div>';
    try {
      const res = await fetch(`/api/geocode?q=${encodeURIComponent(q)}`);
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Geocode failed');
      if (!data.results || data.results.length === 0) {
        box.innerHTML = '<div style="font-size:12px;color:#555;">No matching locations found.</div>';
        return;
      }
      box.innerHTML = '';
      data.results.forEach((item) => {
        const row = document.createElement('div');
        row.className = 'manual-loc-item';
        row.innerHTML = `<span>${escapeHtml(item.display_name)}</span><strong style="color:var(--blue);white-space:nowrap;">Select</strong>`;
        row.addEventListener('click', async () => {
          box.innerHTML = '';
          document.getElementById('manual-loc-bar').style.display = 'none';
          await setReferenceLocation(item.latitude, item.longitude, null, 'manual');
          showLocBanner('info', `Reference location set to ${item.name}.`);
          if (state.pendingSearchOpenMap) {
            state.pendingSearchOpenMap = false;
            executeNearbySearch(true);
          }
        });
        box.appendChild(row);
      });
    } catch (err) {
      box.innerHTML = `<div style="font-size:12px;color:var(--danger);">${escapeHtml(err.message)}</div>`;
    }
  }
  document.getElementById('manual-loc-search-btn').addEventListener('click', runManualGeocode);
  document.getElementById('manual-loc-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') runManualGeocode(); });

  /* =========================================================
     8. SMART SEARCH ENGINE
  ========================================================= */
  let categoryAutoSearchTimer = null;
  let multiSelectMode = false;

  document.getElementById('multi-select-toggle').addEventListener('click', (e) => {
    multiSelectMode = !multiSelectMode;
    e.currentTarget.classList.toggle('active', multiSelectMode);
    e.currentTarget.textContent = `Multi-Select: ${multiSelectMode ? 'ON' : 'OFF'}`;
  });

  function resetResultFilters() {
    state.filters = { name: '', sort: state.filters.sort || 'nearest', maxDistKm: 'all', openNow: false, hasPhone: false, hasWeb: false };
    document.getElementById('filter-name-input').value = '';
    document.getElementById('filter-max-dist').value = 'all';
    document.getElementById('filter-open-now').classList.remove('active');
    document.getElementById('filter-has-phone').classList.remove('active');
    document.getElementById('filter-has-web').classList.remove('active');
  }

  function renderCategories() {
    const grid = document.getElementById('category-grid');
    grid.innerHTML = '';
    CATEGORIES.forEach((cat) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'cat-card' + (state.selectedCategories.has(cat.key) ? ' is-selected' : '');
      btn.setAttribute('data-cursor-label', 'Scan');
      btn.innerHTML = `
        <span class="cat-check"></span>
        <div class="cat-icon" style="background:${cat.color}22;color:${cat.color};border:1px solid ${cat.color}66;">${cat.icon}</div>
        <div class="cat-name">${escapeHtml(cat.label)}</div>
      `;
      btn.addEventListener('click', (ev) => {
        const isMulti = multiSelectMode || ev.ctrlKey || ev.metaKey || ev.shiftKey;
        if (isMulti) {
          if (state.selectedCategories.has(cat.key)) state.selectedCategories.delete(cat.key);
          else state.selectedCategories.add(cat.key);
        } else {
          // Single-click switches cleanly to this category, clears stale text query, and opens Live Map
          state.selectedCategories.clear();
          state.selectedCategories.add(cat.key);
          document.getElementById('smart-search-input').value = '';
        }
        renderCategories();
        syncQuickGlowBar();

        clearTimeout(categoryAutoSearchTimer);
        if (state.selectedCategories.size > 0) {
          categoryAutoSearchTimer = setTimeout(() => executeNearbySearch(!isMulti), 120);
        }
      });
      grid.appendChild(btn);
    });
    syncQuickGlowBar();
  }

  document.querySelectorAll('#radius-pills .radius-pill[data-radius]').forEach((pill) => {
    pill.addEventListener('click', () => {
      document.querySelectorAll('#radius-pills .radius-pill[data-radius]').forEach((p) => p.classList.remove('active'));
      pill.classList.add('active');
      state.radiusM = Number(pill.dataset.radius);
      if (state.userLat !== null && (state.selectedCategories.size > 0 || state.lastQuery)) executeNearbySearch(state.activeView === 'livemap');
    });
  });

  document.querySelectorAll('.suggestion-chip[data-suggest]').forEach((chip) => {
    chip.addEventListener('click', () => {
      document.getElementById('smart-search-input').value = chip.dataset.suggest;
      state.selectedCategories.clear();
      renderCategories();
      executeNearbySearch(true);
    });
  });

  function addRecentSearchChip(text) {
    if (!text) return;
    state.recentSearches = [text, ...state.recentSearches.filter((x) => x !== text)].slice(0, 5);
    const row = document.getElementById('recent-searches-row');
    row.style.display = 'flex';
    row.innerHTML = '<span style="font-family:var(--mono);font-size:10px;color:var(--blue);text-transform:uppercase;letter-spacing:0.08em;">Recent:</span>';
    state.recentSearches.forEach((q) => {
      const b = document.createElement('button');
      b.type = 'button';
      b.className = 'suggestion-chip';
      b.textContent = q;
      b.addEventListener('click', () => {
        document.getElementById('smart-search-input').value = q;
        state.selectedCategories.clear();
        renderCategories();
        executeNearbySearch(true);
      });
      row.appendChild(b);
    });
  }

  async function executeNearbySearch(autoOpenMap = false) {
    const queryText = document.getElementById('smart-search-input').value.trim();
    const banner = document.getElementById('search-feedback-banner');
    banner.style.display = 'none';

    if (state.userLat === null || state.userLon === null) {
      state.pendingSearchOpenMap = true;
      switchView('dashboard');
      showLocBanner('warn', 'Acquiring your GPS location — once locked, nearby places will automatically glow on the Live Map.');
      document.getElementById('location-card').scrollIntoView({ behavior: 'smooth', block: 'center' });
      detectMyLiveLocation();
      return;
    }

    if (state.selectedCategories.size === 0 && !queryText) {
      banner.className = 'state-banner warn';
      banner.innerHTML = '<span>Select at least one category card or enter a search query (e.g. "petrol").</span>';
      banner.style.display = 'flex';
      return;
    }

    state.lastQuery = queryText;
    if (queryText) addRecentSearchChip(queryText);
    resetResultFilters();
    state.selectedDest = null;
    state.currentRoute = null;
    state.touchedPreviewPlace = null;
    document.getElementById('map-touch-preview').classList.remove('is-visible');
    clearRouteLines();
    resetDestinationCard(false, 'Scanning Live Map...');

    document.getElementById('results-container').innerHTML = '<div style="display:flex;flex-direction:column;gap:10px;"><div class="skeleton"></div><div class="skeleton"></div><div class="skeleton"></div></div>';

    if (autoOpenMap === true) {
      document.getElementById('map-portal-shell').classList.add('has-glow-results');
      switchView('livemap');
    }

    const params = new URLSearchParams({
      latitude: String(state.userLat),
      longitude: String(state.userLon),
      radius: String(state.radiusM),
      category: Array.from(state.selectedCategories).join(','),
      custom_query: queryText
    });

    try {
      const res = await fetch(`/api/nearby?${params.toString()}`);
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Failed to query OpenStreetMap.');

      if (data.interpreted && data.interpreted.radius_m && data.interpreted.radius_m !== state.radiusM) {
        state.radiusM = data.interpreted.radius_m;
        document.querySelectorAll('#radius-pills .radius-pill[data-radius]').forEach((p) => {
          p.classList.toggle('active', Number(p.dataset.radius) === state.radiusM);
        });
      }

      state.results = data.places || [];
      state.analytics = data.analytics || null;
      state.searchesCount += 1;
      refreshProfileDiagnostics();

      const interpretedCats = data.interpreted?.categories || [];
      if (state.selectedCategories.size === 0 && interpretedCats.length > 0) {
        interpretedCats.forEach((ck) => state.selectedCategories.add(ck));
        renderCategories();
      }
      syncQuickGlowBar(interpretedCats);

      if (data.notice) {
        banner.className = 'state-banner info';
        banner.innerHTML = `<span>${escapeHtml(data.notice)}</span><button class="btn btn-primary btn-sm" onclick="document.getElementById('results-open-map-btn').click()">View on Live Map</button>`;
        banner.style.display = 'flex';
      }

      renderAnalytics(state.analytics);
      applyFiltersAndRender();
      renderDestQuickPicks();

      if (state.prefs.historyConsent) {
        saveHistoryEntry({
          entry_type: 'search',
          query: queryText || Array.from(state.selectedCategories).map((k) => CATEGORIES.find((c) => c.key === k)?.label).join(', '),
          category: Array.from(state.selectedCategories).join(',') || interpretedCats.join(','),
          latitude: state.userLat,
          longitude: state.userLon,
          location_label: state.addressLabel
        });
      }

      if (autoOpenMap === true) {
        if (leafletMap) leafletMap.invalidateSize();
      } else {
        document.getElementById('results-panel').scrollIntoView({ behavior: 'smooth', block: 'start' });
      }

      if (state.results.length > 0) {
        await selectDestination(state.results[0], false);
      } else {
        resetDestinationCard(true);
      }
    } catch (err) {
      state.results = [];
      state.analytics = null;
      document.getElementById('analytics-section').style.display = 'none';
      banner.className = 'state-banner error';
      banner.innerHTML = `<span>${escapeHtml(err.message)}</span><button class="btn btn-secondary btn-sm" id="retry-search-btn" type="button">Retry</button>`;
      banner.style.display = 'flex';
      document.getElementById('retry-search-btn')?.addEventListener('click', () => executeNearbySearch(autoOpenMap === true));
      document.getElementById('results-container').innerHTML = `<div class="empty-state">${escapeHtml(err.message)}</div>`;
      resetDestinationCard(false);
    }
  }

  document.getElementById('smart-search-btn').addEventListener('click', () => executeNearbySearch(true));
  document.getElementById('smart-search-input').addEventListener('keydown', (e) => { if (e.key === 'Enter') executeNearbySearch(true); });
  document.getElementById('clear-search-btn').addEventListener('click', () => {
    document.getElementById('smart-search-input').value = '';
    state.selectedCategories.clear();
    state.lastQuery = '';
    state.results = [];
    state.analytics = null;
    state.selectedDest = null;
    state.currentRoute = null;
    state.touchedPreviewPlace = null;
    document.getElementById('map-touch-preview').classList.remove('is-visible');
    document.getElementById('map-portal-shell').classList.remove('has-glow-results');
    clearRouteLines();
    renderCategories();
    syncQuickGlowBar();
    resetDestinationCard(false);
    document.getElementById('search-feedback-banner').style.display = 'none';
    document.getElementById('analytics-section').style.display = 'none';
    document.getElementById('results-count-sub').textContent = 'Search a category or keyword to illuminate glowing pins on the map.';
    document.getElementById('results-container').innerHTML = '<div class="empty-state">Search cleared.</div>';
    if (poiLayerGroup) poiLayerGroup.clearLayers();
  });

  /* =========================================================
     9. ANALYTICS DASHBOARD & CHART.JS
  ========================================================= */
  const chartInstances = {};

  function animateCounter(el, target, decimals = 0, suffix = '') {
    const reduced = window.matchMedia('(prefers-reduced-motion: reduce)').matches || state.prefs.reduceMotion;
    if (reduced) { el.textContent = target.toFixed(decimals) + suffix; return; }
    const start = performance.now();
    const step = (now) => {
      const t = Math.min(1, (now - start) / 600);
      el.textContent = (target * easeInOutCubic(t)).toFixed(decimals) + suffix;
      if (t < 1) requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
  }

  function renderAnalytics(analytics) {
    const section = document.getElementById('analytics-section');
    if (!analytics) { section.style.display = 'none'; return; }
    section.style.display = 'block';

    const grid = document.getElementById('analytics-stats-grid');
    const nearest = analytics.nearest;
    const farthest = analytics.farthest;

    const cards = [
      { label: 'Total Found', val: analytics.total_found, dec: 0, suf: '', sub: 'OpenStreetMap POIs' },
      { label: 'Nearest Place', val: nearest ? nearest.distance_km : 0, dec: 2, suf: ' km', sub: nearest ? nearest.name : 'None' },
      { label: 'Farthest Place', val: farthest ? farthest.distance_km : 0, dec: 2, suf: ' km', sub: farthest ? farthest.name : 'None' },
      { label: 'Average Dist', val: analytics.average_distance_km, dec: 2, suf: ' km', sub: 'Mean radius spread' },
      { label: 'Within 1 km', val: analytics.within_1km, dec: 0, suf: '', sub: 'Immediate zone' },
      { label: 'Within 5 km', val: analytics.within_5km, dec: 0, suf: '', sub: 'Local zone' },
      { label: 'Search Radius', val: analytics.search_radius_km, dec: 1, suf: ' km', sub: 'Active scan ring' }
    ];

    grid.innerHTML = '';
    cards.forEach((c) => {
      const div = document.createElement('div');
      div.className = 'stat-card';
      div.innerHTML = `
        <div class="stat-label">${escapeHtml(c.label)}</div>
        <div class="stat-value">0</div>
        <div class="stat-sub" title="${escapeAttr(c.sub)}">${escapeHtml(c.sub)}</div>
      `;
      grid.appendChild(div);
      animateCounter(div.querySelector('.stat-value'), c.val, c.dec, c.suf);
    });

    renderCharts(analytics);
  }

  function renderCharts(analytics) {
    if (typeof Chart === 'undefined') return;
    Object.values(chartInstances).forEach((ch) => ch && ch.destroy());

    const commonFont = { color: '#A1A1AA', family: 'JetBrains Mono, monospace', size: 10 };

    chartInstances.buckets = new Chart(document.getElementById('chart-distance-buckets'), {
      type: 'bar',
      data: {
        labels: Object.keys(analytics.distance_buckets || {}),
        datasets: [{
          data: Object.values(analytics.distance_buckets || {}),
          backgroundColor: 'rgba(47, 99, 255, 0.72)',
          borderColor: '#2F63FF',
          borderWidth: 1,
          borderRadius: 6
        }]
      },
      options: {
        responsive: true, maintainAspectRatio: false, plugins: { legend: { display: false } },
        scales: { x: { ticks: commonFont, grid: { color: 'rgba(255,255,255,0.06)' } }, y: { beginAtZero: true, ticks: { ...commonFont, precision: 0 }, grid: { color: 'rgba(255,255,255,0.06)' } } }
      }
    });

    const catLabels = Object.keys(analytics.category_distribution || {});
    const catValues = Object.values(analytics.category_distribution || {});
    const palette = ['#2F63FF', '#F59E0B', '#22C55E', '#EF4444', '#00E5FF', '#A855F7', '#EC4899'];
    chartInstances.categories = new Chart(document.getElementById('chart-categories'), {
      type: 'doughnut',
      data: {
        labels: catLabels.length ? catLabels : ['No Results'],
        datasets: [{ data: catValues.length ? catValues : [0], backgroundColor: palette.slice(0, Math.max(1, catLabels.length)), borderColor: '#121212', borderWidth: 2 }]
      },
      options: { responsive: true, maintainAspectRatio: false, plugins: { legend: { position: 'right', labels: { color: '#E4E4E7', boxWidth: 10, font: { size: 11 } } } } }
    });

    const top8 = state.results.slice(0, 8);
    chartInstances.comparison = new Chart(document.getElementById('chart-comparison'), {
      type: 'bar',
      data: {
        labels: top8.map((p) => p.name.length > 18 ? p.name.slice(0, 17) + '…' : p.name),
        datasets: [{ data: top8.map((p) => p.distance_km), backgroundColor: 'rgba(0, 229, 255, 0.55)', borderColor: '#00E5FF', borderWidth: 1, borderRadius: 4 }]
      },
      options: {
        indexAxis: 'y', responsive: true, maintainAspectRatio: false, plugins: { legend: { display: false } },
        scales: { x: { beginAtZero: true, ticks: commonFont, grid: { color: 'rgba(255,255,255,0.06)' } }, y: { ticks: commonFont, grid: { display: false } } }
      }
    });

    const rings = [1, 2, 3, 5, 10, 15, 20].filter((r) => r <= Math.max(5, analytics.search_radius_km));
    chartInstances.density = new Chart(document.getElementById('chart-density'), {
      type: 'line',
      data: {
        labels: rings.map((r) => `≤ ${r} km`),
        datasets: [{
          data: rings.map((r) => state.results.filter((p) => p.distance_km <= r).length),
          borderColor: '#2F63FF', backgroundColor: 'rgba(47, 99, 255, 0.18)', fill: true, tension: 0.3, pointRadius: 4, pointBackgroundColor: '#2F63FF'
        }]
      },
      options: {
        responsive: true, maintainAspectRatio: false, plugins: { legend: { display: false } },
        scales: { x: { ticks: commonFont, grid: { color: 'rgba(255,255,255,0.06)' } }, y: { beginAtZero: true, ticks: { ...commonFont, precision: 0 }, grid: { color: 'rgba(255,255,255,0.06)' } } }
      }
    });
  }

  /* =========================================================
     10. FILTERS, OPENING HOURS & RESULT CARDS
  ========================================================= */
  function evaluateOsmOpeningHours(oh) {
    if (!oh) return 'unknown';
    const raw = oh.trim();
    if (/^24\/7$/i.test(raw)) return 'open';
    const daysMap = ['Su', 'Mo', 'Tu', 'We', 'Th', 'Fr', 'Sa'];
    const now = new Date();
    const todayIdx = now.getDay();
    const todayCode = daysMap[todayIdx];
    const nowMins = now.getHours() * 60 + now.getMinutes();

    let matchedAny = false, isOpen = false;
    for (const rule of raw.split(';').map((s) => s.trim()).filter(Boolean)) {
      const m = rule.match(/^(?:([A-Za-z,-]+)\s+)?(\d{1,2}:\d{2}\s*-\s*\d{1,2}:\d{2}|off)$/i);
      if (!m) continue;
      const daySpec = m[1], timeSpec = m[2].toLowerCase();
      let appliesToday = true;
      if (daySpec) {
        appliesToday = false;
        for (const p of daySpec.split(',')) {
          if (p.includes('-')) {
            const [d1, d2] = p.split('-');
            const i1 = daysMap.findIndex((d) => d.toLowerCase() === d1.trim().toLowerCase());
            const i2 = daysMap.findIndex((d) => d.toLowerCase() === d2.trim().toLowerCase());
            if (i1 !== -1 && i2 !== -1 && (i1 <= i2 ? (todayIdx >= i1 && todayIdx <= i2) : (todayIdx >= i1 || todayIdx <= i2))) appliesToday = true;
          } else if (p.trim().toLowerCase() === todayCode.toLowerCase()) appliesToday = true;
        }
      }
      if (!appliesToday) continue;
      matchedAny = true;
      if (timeSpec === 'off') { isOpen = false; continue; }
      const [tStart, tEnd] = timeSpec.split('-').map((t) => { const [hh, mm] = t.trim().split(':').map(Number); return hh * 60 + mm; });
      if (tEnd < tStart ? (nowMins >= tStart || nowMins <= tEnd) : (nowMins >= tStart && nowMins <= tEnd)) isOpen = true;
    }
    return matchedAny ? (isOpen ? 'open' : 'closed') : 'unknown';
  }

  function getFilteredResults() {
    let list = [...state.results];
    const q = state.filters.name.trim().toLowerCase();
    if (q) list = list.filter((p) => (p.name + ' ' + (p.address || '') + ' ' + p.category_label).toLowerCase().includes(q));
    if (state.filters.maxDistKm !== 'all') list = list.filter((p) => p.distance_km <= Number(state.filters.maxDistKm));
    if (state.filters.hasPhone) list = list.filter((p) => Boolean(p.phone));
    if (state.filters.hasWeb) list = list.filter((p) => Boolean(p.website));
    if (state.filters.openNow) list = list.filter((p) => evaluateOsmOpeningHours(p.opening_hours) === 'open');
    list.sort((a, b) => state.filters.sort === 'farthest' ? b.distance_m - a.distance_m : a.distance_m - b.distance_m);
    return list;
  }

  function applyFiltersAndRender() {
    const filtered = getFilteredResults();
    renderResultsCards(filtered);
    renderMapMarkers(filtered);

    const openHoursNote = document.getElementById('open-hours-note');
    if (state.filters.openNow) {
      const missingCount = state.results.filter((p) => !p.opening_hours).length;
      openHoursNote.style.display = 'block';
      openHoursNote.textContent = `Open Now evaluates verified OSM opening_hours tags (${missingCount} of ${state.results.length} places have no hours listed).`;
    } else {
      openHoursNote.style.display = 'none';
    }
  }

  function renderResultsCards(list) {
    const container = document.getElementById('results-container');
    document.getElementById('results-count-sub').textContent = `${list.length} of ${state.results.length} real places glowing on map.`;

    if (list.length === 0) {
      if (state.results.length === 0) {
        container.innerHTML = `
          <div class="empty-state">
            <div style="font-weight:600;color:#fff;margin-bottom:6px;">No places found within ${(state.radiusM / 1000).toFixed(1)} km</div>
            <div style="font-size:12.5px;margin-bottom:12px;">Try expanding the search radius or checking spelling.</div>
            <div style="display:flex;gap:8px;justify-content:center;flex-wrap:wrap;">
              <button class="btn btn-primary btn-sm" id="expand-10km-btn" type="button">Search Within 10 km</button>
              <button class="btn btn-secondary btn-sm" id="expand-20km-btn" type="button">Search Within 20 km</button>
            </div>
          </div>
        `;
        document.getElementById('expand-10km-btn')?.addEventListener('click', () => {
          document.querySelector('#radius-pills .radius-pill[data-radius="10000"]')?.click();
        });
        document.getElementById('expand-20km-btn')?.addEventListener('click', () => {
          document.querySelector('#radius-pills .radius-pill[data-radius="20000"]')?.click();
        });
      } else {
        container.innerHTML = `
          <div class="empty-state">
            <div style="font-weight:600;color:#fff;margin-bottom:6px;">All ${state.results.length} found places are hidden by active filters</div>
            <div style="font-size:12.5px;margin-bottom:12px;">Reset name, distance, Open Now, Phone, or Website filters to see them.</div>
            <button class="btn btn-primary btn-sm" id="reset-filters-inline-btn" type="button">Reset All Filters</button>
          </div>
        `;
        document.getElementById('reset-filters-inline-btn')?.addEventListener('click', () => {
          resetResultFilters();
          applyFiltersAndRender();
        });
      }
      return;
    }

    const nearestId = state.results.length > 0 ? state.results[0].id : null;
    const wrapper = document.createElement('div');
    wrapper.className = 'results-list' + (state.viewMode === 'grid' ? ' is-grid' : '');

    list.forEach((p, idx) => {
      const openState = evaluateOsmOpeningHours(p.opening_hours);
      const isNearest = p.id === nearestId;
      const isSelected = state.selectedDest && state.selectedDest.id === p.id;

      const card = document.createElement('article');
      card.className = `result-card${isNearest ? ' is-nearest' : ''}${isSelected ? ' is-selected' : ''}`;
      card.style.setProperty('--stagger-i', String(Math.min(idx, 14)));

      card.innerHTML = `
        <div class="result-top">
          <div>
            <h4 class="result-name">${escapeHtml(p.name)}</h4>
            <div class="result-badges">
              <span class="badge" style="border-color:${p.color}88;color:${p.color};">${escapeHtml(p.category_label)}</span>
              ${isNearest ? '<span class="badge badge-nearest">NEAREST</span>' : ''}
              ${openState === 'open' ? '<span class="badge badge-open">Open Now</span>' : ''}
              ${openState === 'closed' ? '<span class="badge badge-closed">Closed</span>' : ''}
            </div>
          </div>
          <div class="dist-pill">${formatDistance(p.distance_m)}</div>
        </div>
        <div class="result-meta">
          <div>📍 ${escapeHtml(p.address || 'Address not listed in OpenStreetMap')}</div>
          ${p.phone ? `<div>📞 <a href="tel:${escapeAttr(p.phone)}">${escapeHtml(p.phone)}</a></div>` : ''}
          ${p.opening_hours ? `<div>🕒 ${escapeHtml(p.opening_hours)}</div>` : ''}
          ${p.website ? `<div>🌐 <a href="${escapeAttr(p.website)}" target="_blank" rel="noopener noreferrer">${escapeHtml(p.website)}</a></div>` : ''}
        </div>
        <div class="result-actions">
          <button class="btn btn-secondary btn-sm btn-view-map" type="button">Glow on Map</button>
          <button class="btn btn-primary btn-sm btn-directions" type="button" data-cursor-label="Navigate">Navigate Here</button>
        </div>
      `;

      // Hover card highlights & previews on map; clicking card body focuses & glows on map
      card.addEventListener('mouseenter', () => {
        if (!state.isNavigating) previewNavigationForPlace(p, false);
      });
      card.addEventListener('click', (ev) => {
        if (ev.target && ev.target.closest && ev.target.closest('button, a')) return;
        switchView('livemap');
        setTimeout(() => {
          if (leafletMap) { leafletMap.invalidateSize(); leafletMap.flyTo([p.latitude, p.longitude], 17, { duration: 0.8 }); }
          previewNavigationForPlace(p, true);
          selectDestination(p, false);
        }, 90);
      });
      card.querySelector('.btn-view-map').addEventListener('click', () => {
        switchView('livemap');
        setTimeout(() => {
          if (leafletMap) { leafletMap.invalidateSize(); leafletMap.flyTo([p.latitude, p.longitude], 17, { duration: 0.8 }); }
          previewNavigationForPlace(p, true);
          selectDestination(p, false);
        }, 90);
      });
      card.querySelector('.btn-directions').addEventListener('click', () => navigateDirectlyToPlace(p));
      wrapper.appendChild(card);
    });

    container.innerHTML = '';
    container.appendChild(wrapper);
  }

  document.getElementById('filter-name-input').addEventListener('input', (e) => { state.filters.name = e.target.value; applyFiltersAndRender(); });
  document.getElementById('filter-sort').addEventListener('change', (e) => { state.filters.sort = e.target.value; applyFiltersAndRender(); });
  document.getElementById('filter-max-dist').addEventListener('change', (e) => { state.filters.maxDistKm = e.target.value; applyFiltersAndRender(); });
  document.getElementById('filter-open-now').addEventListener('click', (e) => { state.filters.openNow = !state.filters.openNow; e.currentTarget.classList.toggle('active', state.filters.openNow); applyFiltersAndRender(); });
  document.getElementById('filter-has-phone').addEventListener('click', (e) => { state.filters.hasPhone = !state.filters.hasPhone; e.currentTarget.classList.toggle('active', state.filters.hasPhone); applyFiltersAndRender(); });
  document.getElementById('filter-has-web').addEventListener('click', (e) => { state.filters.hasWeb = !state.filters.hasWeb; e.currentTarget.classList.toggle('active', state.filters.hasWeb); applyFiltersAndRender(); });
  document.getElementById('view-list-btn').addEventListener('click', () => { state.viewMode = 'list'; applyFiltersAndRender(); });
  document.getElementById('view-grid-btn').addEventListener('click', () => { state.viewMode = 'grid'; applyFiltersAndRender(); });

  /* =========================================================
     11. DESTINATION SELECTION, OSRM ROUTING & LIVE NAVIGATION
  ========================================================= */
  function buildGoogleMapsUrl(dest, mode) {
    const gMode = mode === 'cycling' ? 'bicycling' : mode;
    if (state.userLat !== null && state.userLon !== null) {
      return `https://www.google.com/maps/dir/?api=1&origin=${state.userLat.toFixed(6)},${state.userLon.toFixed(6)}&destination=${dest.latitude.toFixed(6)},${dest.longitude.toFixed(6)}&travelmode=${gMode}`;
    }
    return `https://www.google.com/maps/search/?api=1&query=${dest.latitude.toFixed(6)},${dest.longitude.toFixed(6)}`;
  }

  function resetDestinationCard(emptySearch = false, badgeOverride = null) {
    document.getElementById('dest-details-body').style.display = 'none';
    const emptyMsg = document.getElementById('dest-empty-msg');
    emptyMsg.style.display = 'block';
    document.getElementById('dest-question-title').textContent = emptySearch ? 'No Matching Places Found' : 'Where would you like to go?';
    document.getElementById('dest-status-badge').textContent = badgeOverride || (emptySearch ? '0 Found' : 'No destination selected');
    emptyMsg.textContent = emptySearch
      ? 'No matching places found in this radius. Try expanding the radius (10 km / 20 km) or pick another category pill above.'
      : 'Hover/touch any glowing marker on the map to preview its route, or tap a Quick Navigation / Nearby category to auto-load the nearest destination route.';
    renderDestQuickPicks();
  }

  function renderDestQuickPicks() {
    const wrap = document.getElementById('dest-quick-picks');
    if (!wrap) return;
    const top = (state.results || []).slice(0, 5);
    if (!top.length) {
      wrap.style.display = 'none';
      wrap.innerHTML = '';
      return;
    }
    wrap.style.display = 'flex';
    wrap.innerHTML = '<span style="font-family:var(--mono);font-size:10px;color:var(--muted);text-transform:uppercase;letter-spacing:0.08em;">Top Nearest:</span>';
    top.forEach((p, idx) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'dest-quick-pick' + (state.selectedDest && state.selectedDest.id === p.id ? ' active' : '');
      btn.textContent = `${idx + 1}. ${p.name} (${formatDistance(p.distance_m)})`;
      btn.addEventListener('click', () => selectDestination(p, true));
      wrap.appendChild(btn);
    });
  }

  async function selectDestination(place, focusMap = true) {
    state.selectedDest = place;
    document.getElementById('dest-empty-msg').style.display = 'none';
    document.getElementById('dest-details-body').style.display = 'block';
    document.getElementById('dest-status-badge').textContent = place.category_label;
    document.getElementById('dest-question-title').textContent = `Navigate to ${place.name}`;

    document.getElementById('prev-dest-name').textContent = place.name;
    document.getElementById('prev-dest-addr').textContent = place.address || `${place.latitude.toFixed(5)}, ${place.longitude.toFixed(5)}`;
    document.getElementById('prev-start-loc').textContent = state.addressLabel || (state.userLat !== null ? `${state.userLat.toFixed(4)}, ${state.userLon.toFixed(4)}` : 'Location not set');
    document.getElementById('portal-target-name').textContent = place.name;
    document.getElementById('portal-cta-title').textContent = `Navigate to ${place.name}`;

    renderResultsCards(getFilteredResults());
    renderDestQuickPicks();
    if (focusMap && leafletMap) {
      if (state.userLat !== null) leafletMap.flyToBounds([[state.userLat, state.userLon], [place.latitude, place.longitude]], { padding: [60, 60], duration: 0.9 });
      else leafletMap.flyTo([place.latitude, place.longitude], 16, { duration: 0.9 });
    }
    refreshProfileDiagnostics();
    await updateDestinationPreviewRoute();
  }

  async function updateDestinationPreviewRoute() {
    const dest = state.selectedDest;
    if (!dest) return;
    const gmapsUrl = buildGoogleMapsUrl(dest, state.travelMode);
    document.getElementById('prev-gmaps-link').href = gmapsUrl;
    document.getElementById('hud-gmaps-link').href = gmapsUrl;
    const errBox = document.getElementById('route-error-notice');
    errBox.style.display = 'none';

    if (state.userLat === null || state.userLon === null) {
      document.getElementById('prev-dest-eta').textContent = 'Set location first';
      return;
    }

    document.getElementById('prev-dest-eta').textContent = 'Calculating route...';
    try {
      const params = new URLSearchParams({
        start_lat: String(state.userLat),
        start_lon: String(state.userLon),
        end_lat: String(dest.latitude),
        end_lon: String(dest.longitude),
        mode: state.travelMode
      });
      const res = await fetch(`/api/route?${params.toString()}`);
      const data = await res.json();
      if (!res.ok) throw new Error(data.error || 'Routing service unavailable');

      state.currentRoute = data;
      state.currentRoute.initialDistanceM = data.distance_m;
      document.getElementById('prev-dest-eta').textContent = `${formatDistance(data.distance_m)} · ${formatDuration(data.duration_s)}`;
      document.getElementById('prev-gmaps-link').href = data.google_maps_url || gmapsUrl;
      document.getElementById('hud-gmaps-link').href = data.google_maps_url || gmapsUrl;

      drawAnimatedRoute(data.coordinates);
      updateNavHudPanel();
    } catch (err) {
      state.currentRoute = null;
      clearRouteLines();
      document.getElementById('prev-dest-eta').textContent = `${formatDistance(dest.distance_m)} (straight-line)`;
      errBox.className = 'state-banner warn';
      errBox.innerHTML = `<span>OSRM route unavailable (${escapeHtml(err.message)}).</span><a class="btn btn-primary btn-sm" href="${escapeAttr(gmapsUrl)}" target="_blank" rel="noopener noreferrer">Open Google Maps</a>`;
      errBox.style.display = 'flex';
    }
  }

  document.querySelectorAll('.mode-pill').forEach((pill) => {
    pill.addEventListener('click', () => {
      document.querySelectorAll('.mode-pill').forEach((p) => p.classList.remove('active'));
      pill.classList.add('active');
      state.travelMode = pill.dataset.mode;
      updateDestinationPreviewRoute();
    });
  });

  function updateNavHudPanel() {
    const dest = state.selectedDest;
    if (!dest) return;
    document.getElementById('hud-dest-name').textContent = dest.name;
    document.getElementById('hud-dest-addr').textContent = dest.address || `${dest.latitude.toFixed(4)}, ${dest.longitude.toFixed(4)}`;
    document.getElementById('hud-cur-loc').textContent = state.addressLabel || (state.userLat !== null ? `${state.userLat.toFixed(4)}, ${state.userLon.toFixed(4)}` : '--');
    document.getElementById('hud-gps-mode').textContent = state.locationSource === 'gps' ? 'Live GPS Watch Active' : 'Manual Origin (Static)';

    if (state.userLat !== null) {
      const remDirectM = haversineM(state.userLat, state.userLon, dest.latitude, dest.longitude);
      let remDisplayM = remDirectM, etaSec = null, pct = 0;

      if (state.currentRoute) {
        const initM = state.currentRoute.initialDistanceM || state.currentRoute.distance_m || remDirectM;
        remDisplayM = Math.max(0, Math.min(state.currentRoute.distance_m, remDirectM * (state.currentRoute.distance_m / Math.max(1, dest.distance_m))));
        const ratio = initM > 0 ? Math.max(0, Math.min(1, 1 - remDisplayM / initM)) : 0;
        pct = Math.round(ratio * 100);
        const avgSpeed = state.currentRoute.duration_s > 0 ? state.currentRoute.distance_m / state.currentRoute.duration_s : 8;
        etaSec = remDisplayM / Math.max(0.8, avgSpeed);
      }

      document.getElementById('hud-dist-rem').textContent = formatDistance(remDisplayM);
      document.getElementById('hud-eta').textContent = etaSec !== null ? formatDuration(etaSec) : 'Open Google Maps';
      document.getElementById('hud-progress-pct').textContent = `${pct}%`;
      document.getElementById('hud-progress-fill').style.width = `${pct}%`;
    }

    const stepsPanel = document.getElementById('nav-steps-panel');
    const stepsList = document.getElementById('nav-steps-list');
    if (state.currentRoute && state.currentRoute.steps && state.currentRoute.steps.length) {
      stepsPanel.style.display = 'block';
      stepsList.innerHTML = state.currentRoute.steps.map((s) => `
        <div class="nav-step-row">
          <span>${escapeHtml(capitalize(s.type))} ${escapeHtml(s.modifier)} · <strong>${escapeHtml(s.name)}</strong></span>
          <span style="color:var(--blue);white-space:nowrap;">${formatDistance(s.distance_m)}</span>
        </div>
      `).join('');
    } else stepsPanel.style.display = 'none';
  }

  function startLiveNavigation() {
    if (!state.selectedDest) return;
    if (state.userLat === null) {
      showLocBanner('warn', 'Detect GPS or set your starting location before starting navigation.');
      return;
    }

    if (state.prefs.historyConsent) {
      saveHistoryEntry({
        entry_type: 'navigation',
        query: state.lastQuery || state.selectedDest.category_label,
        category: state.selectedDest.category,
        latitude: state.userLat,
        longitude: state.userLon,
        location_label: state.addressLabel,
        destination_name: state.selectedDest.name,
        destination_lat: state.selectedDest.latitude,
        destination_lon: state.selectedDest.longitude,
        destination_address: state.selectedDest.address,
        travel_mode: state.travelMode,
        distance_km: state.selectedDest.distance_km
      });
    }

    if (navigator.geolocation && state.locationSource === 'gps') startWatchPosition();
    updateNavHudPanel();
    launchFullscreenPortal(true);
  }

  document.getElementById('start-navigation-btn').addEventListener('click', startLiveNavigation);
  document.getElementById('hud-exit-nav-btn').addEventListener('click', exitFullscreenPortal);
  document.getElementById('hud-recenter-btn').addEventListener('click', () => {
    if (leafletMap && state.userLat !== null) leafletMap.flyTo([state.userLat, state.userLon], 17, { duration: 0.7 });
  });
  document.getElementById('hud-recalc-btn').addEventListener('click', () => {
    document.getElementById('nav-deviation-alert').classList.remove('is-visible');
    updateDestinationPreviewRoute();
  });
  document.getElementById('map-fullscreen-btn').addEventListener('click', () => {
    if (state.isFullscreen) exitFullscreenPortal();
    else launchFullscreenPortal(false);
  });
  document.getElementById('map-recenter-btn').addEventListener('click', () => {
    if (leafletMap && state.userLat !== null) leafletMap.flyTo([state.userLat, state.userLon], 15, { duration: 0.8 });
  });
  document.getElementById('map-cluster-btn').addEventListener('click', (e) => {
    state.clusteringMode = state.clusteringMode === 'auto' ? 'off' : 'auto';
    e.currentTarget.textContent = `Cluster: ${state.clusteringMode === 'auto' ? 'Auto' : 'OFF'}`;
    renderMapMarkers(getFilteredResults());
  });

  function onLiveGpsPosition(lat, lon, accuracy) {
    state.userLat = lat; state.userLon = lon; state.accuracy = accuracy;
    state.locationSource = 'gps'; state.lastUpdated = new Date();
    document.getElementById('loc-lat').textContent = lat.toFixed(6) + '°';
    document.getElementById('loc-lon').textContent = lon.toFixed(6) + '°';
    document.getElementById('loc-acc').textContent = accuracy ? `±${Math.round(accuracy)} m` : '--';
    document.getElementById('loc-updated').textContent = state.lastUpdated.toLocaleTimeString();
    updateUserMapBeacon(lat, lon, accuracy);

    if (state.isNavigating && state.selectedDest) {
      updateNavHudPanel();
      if (state.currentRoute && state.currentRoute.coordinates && state.currentRoute.coordinates.length > 1) {
        const minDistM = minDistanceToPolylineMeters(lat, lon, state.currentRoute.coordinates);
        const alertEl = document.getElementById('nav-deviation-alert');
        if (minDistM > 80) {
          document.getElementById('hud-dev-meters').textContent = String(Math.round(minDistM));
          alertEl.classList.add('is-visible');
          if (state.prefs.autoRecalc) { alertEl.classList.remove('is-visible'); updateDestinationPreviewRoute(); }
        } else alertEl.classList.remove('is-visible');
      }
    }
  }

  /* =========================================================
     12. HISTORY, SETTINGS & DIAGNOSTICS
  ========================================================= */
  async function saveHistoryEntry(payload) {
    if (!state.prefs.historyConsent) return;
    try {
      await fetch('/api/history', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ ...payload, consent_granted: true })
      });
    } catch {}
  }

  async function loadHistory() {
    const container = document.getElementById('history-list-container');
    container.innerHTML = '<div class="skeleton"></div>';
    updateConsentBannerUI();
    try {
      const res = await fetch('/api/history');
      const data = await res.json();
      const items = data.items || [];
      document.getElementById('prof-history-count').textContent = String(items.length);
      if (items.length === 0) {
        container.innerHTML = '<div class="empty-state">No saved searches or destinations yet.</div>';
        return;
      }
      container.innerHTML = '';
      items.forEach((item) => {
        const row = document.createElement('div');
        row.className = 'result-card';
        row.style.marginBottom = '10px';
        const isNav = item.entry_type === 'navigation';
        row.innerHTML = `
          <div class="result-top">
            <div>
              <h4 class="result-name">${escapeHtml(isNav ? (item.destination_name || 'Navigation') : (item.query || item.category || 'Search'))}</h4>
              <div class="result-badges">
                <span class="badge">${isNav ? 'Navigation' : 'Search'}</span>
                ${item.travel_mode ? `<span class="badge">${escapeHtml(capitalize(item.travel_mode))}</span>` : ''}
                ${item.distance_km ? `<span class="badge">${item.distance_km} km</span>` : ''}
              </div>
            </div>
            <div style="font-size:11px;color:var(--muted);">${new Date(item.created_at).toLocaleString()}</div>
          </div>
          <div class="result-meta">
            <div>Origin: ${escapeHtml(item.location_label || (item.latitude ? `${item.latitude.toFixed(4)}, ${item.longitude.toFixed(4)}` : 'Unknown'))}</div>
            ${item.destination_address ? `<div>Destination: ${escapeHtml(item.destination_address)}</div>` : ''}
          </div>
          <div class="result-actions">
            <button class="btn btn-primary btn-sm btn-reopen" type="button">${isNav ? 'Reopen Destination' : 'Re-run Search'}</button>
            <button class="btn btn-danger btn-sm btn-del-item" type="button">Delete</button>
          </div>
        `;
        row.querySelector('.btn-reopen').addEventListener('click', async () => {
          if (item.latitude !== null && item.longitude !== null && state.userLat === null) {
            await setReferenceLocation(item.latitude, item.longitude, null, 'manual');
          }
          if (isNav && item.destination_lat !== null && item.destination_lon !== null) {
            switchView('livemap');
            selectDestination({
              id: `hist/${item.id}`, name: item.destination_name || 'Saved Destination',
              category: item.category || 'custom', category_label: item.category || 'Saved Destination',
              color: '#2F63FF', latitude: item.destination_lat, longitude: item.destination_lon,
              distance_m: (item.distance_km || 0) * 1000, distance_km: item.distance_km || 0,
              address: item.destination_address
            }, true);
          } else {
            switchView('nearby');
            document.getElementById('smart-search-input').value = item.query || '';
            executeNearbySearch(false);
          }
        });
        row.querySelector('.btn-del-item').addEventListener('click', async () => {
          await fetch(`/api/history?id=${item.id}`, { method: 'DELETE' });
          loadHistory();
        });
        container.appendChild(row);
      });
    } catch {
      container.innerHTML = '<div class="state-banner error">Unable to load history.</div>';
    }
  }

  document.getElementById('refresh-history-btn').addEventListener('click', loadHistory);
  document.getElementById('clear-history-btn').addEventListener('click', async () => { await fetch('/api/history', { method: 'DELETE' }); loadHistory(); });

  function updateConsentBannerUI() {
    document.getElementById('history-consent-label').textContent = state.prefs.historyConsent ? 'Enabled' : 'Disabled';
    document.getElementById('toggle-consent-inline-btn').textContent = state.prefs.historyConsent ? 'Disable History Saving' : 'Enable History Saving';
    document.getElementById('setting-history-consent').checked = state.prefs.historyConsent;
  }
  document.getElementById('toggle-consent-inline-btn').addEventListener('click', () => {
    state.prefs.historyConsent = !state.prefs.historyConsent; savePrefs(); updateConsentBannerUI();
  });

  function initSettings() {
    const sConsent = document.getElementById('setting-history-consent');
    const sTiles = document.getElementById('setting-dark-tiles');
    const sRecalc = document.getElementById('setting-auto-recalc');
    const sMotion = document.getElementById('setting-reduce-motion');
    const sRad = document.getElementById('setting-default-radius');
    const sMode = document.getElementById('setting-default-mode');
    const sUnit = document.getElementById('setting-unit');

    sConsent.checked = state.prefs.historyConsent;
    sTiles.checked = state.prefs.darkTiles;
    sRecalc.checked = state.prefs.autoRecalc;
    sMotion.checked = state.prefs.reduceMotion;
    sRad.value = String(state.prefs.defaultRadius);
    sMode.value = state.prefs.defaultMode;
    sUnit.value = state.prefs.unit;

    state.radiusM = state.prefs.defaultRadius;
    state.travelMode = state.prefs.defaultMode;
    document.body.classList.toggle('dark-map-tiles', state.prefs.darkTiles);
    document.body.classList.toggle('reduce-motion', state.prefs.reduceMotion);
    document.querySelectorAll('#radius-pills .radius-pill[data-radius]').forEach((p) => p.classList.toggle('active', Number(p.dataset.radius) === state.radiusM));
    document.querySelectorAll('.mode-pill').forEach((p) => p.classList.toggle('active', p.dataset.mode === state.travelMode));
    updateConsentBannerUI();

    sConsent.addEventListener('change', () => { state.prefs.historyConsent = sConsent.checked; savePrefs(); updateConsentBannerUI(); });
    sTiles.addEventListener('change', () => { state.prefs.darkTiles = sTiles.checked; document.body.classList.toggle('dark-map-tiles', sTiles.checked); savePrefs(); });
    sRecalc.addEventListener('change', () => { state.prefs.autoRecalc = sRecalc.checked; savePrefs(); });
    sMotion.addEventListener('change', () => { state.prefs.reduceMotion = sMotion.checked; document.body.classList.toggle('reduce-motion', sMotion.checked); savePrefs(); });
    sRad.addEventListener('change', () => { state.prefs.defaultRadius = Number(sRad.value); state.radiusM = state.prefs.defaultRadius; savePrefs(); });
    sMode.addEventListener('change', () => { state.prefs.defaultMode = sMode.value; state.travelMode = state.prefs.defaultMode; savePrefs(); });
    sUnit.addEventListener('change', () => { state.prefs.unit = sUnit.value; savePrefs(); applyFiltersAndRender(); });
  }

  function refreshProfileDiagnostics() {
    document.getElementById('diag-secure-context').textContent = window.isSecureContext
      ? `Secure Context Active (${window.location.origin}) — Geolocation Enabled`
      : `Non-Secure Origin (${window.location.origin}) — Use HTTPS or 127.0.0.1`;
    document.getElementById('prof-searches-count').textContent = String(state.searchesCount);
    document.getElementById('prof-coords').textContent = state.userLat !== null ? `${state.userLat.toFixed(4)}, ${state.userLon.toFixed(4)}` : 'None';
    document.getElementById('prof-dest').textContent = state.selectedDest ? state.selectedDest.name : 'None';
  }

  /* =========================================================
     13. GEOMETRY & FORMATTING HELPERS
  ========================================================= */
  function haversineM(lat1, lon1, lat2, lon2) {
    const R = 6371000;
    const p1 = (lat1 * Math.PI) / 180, p2 = (lat2 * Math.PI) / 180;
    const dp = ((lat2 - lat1) * Math.PI) / 180, dl = ((lon2 - lon1) * Math.PI) / 180;
    const a = Math.sin(dp / 2) ** 2 + Math.cos(p1) * Math.cos(p2) * Math.sin(dl / 2) ** 2;
    return R * 2 * Math.atan2(Math.sqrt(a), Math.sqrt(1 - a));
  }

  function minDistanceToPolylineMeters(lat, lon, coords) {
    const cosLat = Math.cos((lat * Math.PI) / 180);
    const toXY = (la, lo) => [lo * 111320 * cosLat, la * 111320];
    const [px, py] = toXY(lat, lon);
    let minD = Infinity;
    for (let i = 0; i < coords.length - 1; i++) {
      const [ax, ay] = toXY(coords[i][0], coords[i][1]);
      const [bx, by] = toXY(coords[i + 1][0], coords[i + 1][1]);
      const dx = bx - ax, dy = by - ay, lenSq = dx * dx + dy * dy;
      let t = lenSq > 0 ? ((px - ax) * dx + (py - ay) * dy) / lenSq : 0;
      t = Math.max(0, Math.min(1, t));
      const d = Math.hypot(px - (ax + t * dx), py - (ay + t * dy));
      if (d < minD) minD = d;
    }
    return minD;
  }

  function formatDistance(meters) {
    if (meters === null || meters === undefined) return '--';
    if (state.prefs.unit === 'imperial') {
      const miles = meters / 1609.344;
      return miles < 0.2 ? `${Math.round(meters * 3.28084)} ft` : `${miles.toFixed(2)} mi`;
    }
    return meters < 1000 ? `${Math.round(meters)} m` : `${(meters / 1000).toFixed(2)} km`;
  }

  function formatDuration(sec) {
    if (!sec && sec !== 0) return '--';
    const mins = Math.max(1, Math.round(sec / 60));
    if (mins < 60) return `${mins} min`;
    return `${Math.floor(mins / 60)} hr ${mins % 60} min`;
  }

  function capitalize(str) { return str ? str.charAt(0).toUpperCase() + str.slice(1) : ''; }
  function escapeHtml(str) {
    return String(str || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;');
  }
  function escapeAttr(str) { return escapeHtml(str); }

  /* =========================================================
     14. NEARBY 3D PICTURE SHELF (VHS-ARCHIVE ANIMATION)
  ========================================================= */
  function initNearbyShelf() {
    const shelf = document.getElementById('vhs-shelf');
    const stage = document.getElementById('vhs-stage');
    const playBtn = document.getElementById('vhs-play');
    const timeEl = document.getElementById('vhs-time');
    const tdot = document.getElementById('vhs-tdot');
    const thit = document.getElementById('vhs-thit');
    const detail = document.getElementById('vhs-detail');
    const blobs = document.getElementById('vhs-blobs');
    const pimg = document.getElementById('vhs-pimg');
    if (!shelf || !stage) return;

    const ITEMS = [
      { key: 'petrol_bunks',     t: 'Petrol Bunks',           sub: 'AMENITY=FUEL · 24/7 ENERGY',      tag: 'FUEL & EV CHARGING',   desc: 'Locate nearby petrol pumps, diesel stations, CNG outlets, and fuel canopies glowing live on your tactical map.' },
      { key: 'vehicle_service',  t: 'Service Centers',        sub: 'SHOP=CAR_REPAIR · DIAGNOSTICS',   tag: 'AUTO & BIKE REPAIR',   desc: 'Find car garages, two-wheeler workshops, authorized service bays, and tyre repair hubs around your route.' },
      { key: 'hospitals',        t: 'Hospitals',              sub: 'AMENITY=HOSPITAL · TRAUMA CARE',  tag: 'EMERGENCY & CLINICS',  desc: 'Discover nearby multispeciality hospitals, emergency trauma centers, and clinics with instant OSRM routing.' },
      { key: 'restaurants',      t: 'Restaurants',            sub: 'AMENITY=RESTAURANT · DINING',     tag: 'FOOD & CAFES',         desc: 'Explore restaurants, fast food, and cafes near your live GPS coordinates with distance and opening hours.' },
      { key: 'pharmacies',       t: 'Pharmacies',             sub: 'AMENITY=PHARMACY · MEDICAL',      tag: '24H CHEMISTS',         desc: 'Scan verified OpenStreetMap chemists and medical stores nearest to your current position.' },
      { key: 'atms',             t: 'ATMs',                   sub: 'AMENITY=ATM · CASH ACCESS',       tag: 'INSTANT BANKING',      desc: 'Pinpoint nearby automated teller machines and cash points within your chosen scan radius.' },
      { key: 'hotels',           t: 'Hotels',                 sub: 'TOURISM=HOTEL · STAYS',           tag: 'LODGING & SUITES',     desc: 'Browse hotels, lodges, and guest houses nearby and preview travel times before you drive.' },
      { key: 'banks',            t: 'Banks',                  sub: 'AMENITY=BANK · BRANCHES',         tag: 'FINANCIAL HUBS',       desc: 'Locate full-service bank branches and credit unions with contact metadata when available.' },
      { key: 'police_stations',  t: 'Police Stations',        sub: 'AMENITY=POLICE · SAFETY',         tag: 'PUBLIC SAFETY',        desc: 'Quickly locate the closest police station and navigate there with live GPS progress tracking.' },
      { key: 'bus_stations',     t: 'Bus Stations',           sub: 'AMENITY=BUS_STATION · TRANSIT',   tag: 'PUBLIC TRANSIT',       desc: 'Find nearby bus terminals and stops mapped on OpenStreetMap around your location.' },
      { key: 'railway_stations', t: 'Railway Stations',       sub: 'RAILWAY=STATION · RAIL NETWORK',  tag: 'TRAINS & METRO',       desc: 'Locate railway and metro stations with distance rings and multi-mode routing.' },
      { key: 'shopping_centers', t: 'Shopping Centers',       sub: 'SHOP=MALL · RETAIL',              tag: 'MALLS & MARKETS',      desc: 'Discover shopping malls, supermarkets, and department stores within your scan zone.' }
    ];

    // Generate high-res bespoke poster cover (474x900) and spine (142x840) artwork per category
    function makePosterArt(item, idx) {
      const cat = CATEGORIES.find((c) => c.key === item.key) || { color: '#2F63FF', icon: '★' };
      const col = cat.color;

      // Cover 474x900
      const cc = document.createElement('canvas');
      cc.width = 474; cc.height = 900;
      const ctx = cc.getContext('2d');
      const g = ctx.createLinearGradient(0, 0, 474, 900);
      g.addColorStop(0, '#0E121B');
      g.addColorStop(0.55, '#171C28');
      g.addColorStop(1, '#090B10');
      ctx.fillStyle = g;
      ctx.fillRect(0, 0, 474, 900);

      // Ambient color glow orb
      const orb = ctx.createRadialGradient(237, 360, 20, 237, 360, 290);
      orb.addColorStop(0, col + 'CC');
      orb.addColorStop(0.45, col + '44');
      orb.addColorStop(1, 'rgba(0,0,0,0)');
      ctx.fillStyle = orb;
      ctx.fillRect(0, 0, 474, 900);

      // Tactical grid lines
      ctx.strokeStyle = 'rgba(255,255,255,0.08)';
      ctx.lineWidth = 1;
      for (let x = 36; x < 474; x += 36) { ctx.beginPath(); ctx.moveTo(x, 0); ctx.lineTo(x, 900); ctx.stroke(); }
      for (let y = 36; y < 900; y += 36) { ctx.beginPath(); ctx.moveTo(0, y); ctx.lineTo(474, y); ctx.stroke(); }

      // Radar circles & visual emblem
      [155, 110, 68].forEach((r, ri) => {
        ctx.beginPath(); ctx.arc(237, 360, r, 0, Math.PI * 2);
        ctx.strokeStyle = ri === 1 ? col : 'rgba(255,255,255,0.28)';
        ctx.lineWidth = ri === 1 ? 3 : 1.5;
        ctx.stroke();
      });

      // Category-specific crisp architectural vector emblem
      ctx.save();
      ctx.translate(237, 360);
      ctx.strokeStyle = '#FFFFFF';
      ctx.fillStyle = '#FFFFFF';
      ctx.lineWidth = 4;
      if (item.key === 'petrol_bunks') {
        ctx.strokeRect(-34, -46, 52, 92);
        ctx.fillStyle = col; ctx.fillRect(-22, -32, 28, 24);
        ctx.beginPath(); ctx.moveTo(18, -24); ctx.lineTo(42, -10); ctx.lineTo(42, 34); ctx.arc(34, 34, 8, 0, Math.PI); ctx.stroke();
      } else if (item.key === 'vehicle_service') {
        ctx.beginPath(); ctx.arc(0, 0, 42, 0, Math.PI * 2); ctx.stroke();
        ctx.beginPath(); ctx.moveTo(-28, 28); ctx.lineTo(28, -28); ctx.lineWidth = 8; ctx.stroke();
      } else if (item.key === 'hospitals') {
        ctx.fillStyle = col; ctx.fillRect(-14, -44, 28, 88); ctx.fillRect(-44, -14, 88, 28);
      } else {
        ctx.font = '68px sans-serif'; ctx.textAlign = 'center'; ctx.textBaseline = 'middle';
        ctx.fillText(cat.icon, 0, 4);
      }
      ctx.restore();

      // Top metadata & Giant condensed poster title
      ctx.fillStyle = 'rgba(255,255,255,0.72)';
      ctx.font = '700 16px monospace';
      ctx.fillText(`GEOINTEL // [${String(idx + 1).padStart(2, '0')}]`, 34, 54);
      ctx.fillStyle = col;
      ctx.fillRect(34, 70, 54, 4);

      ctx.fillStyle = '#FFFFFF';
      ctx.font = '700 58px Anton, Impact, sans-serif';
      const words = item.t.toUpperCase().split(' ');
      let yy = 685;
      words.forEach((w) => { ctx.fillText(w, 34, yy); yy += 62; });

      ctx.fillStyle = 'rgba(255,255,255,0.68)';
      ctx.font = '600 15px monospace';
      ctx.fillText(item.tag, 34, 845);

      // Spine 142x840
      const sc = document.createElement('canvas');
      sc.width = 142; sc.height = 840;
      const sctx = sc.getContext('2d');
      sctx.fillStyle = '#141720';
      sctx.fillRect(0, 0, 142, 840);
      sctx.fillStyle = col;
      sctx.fillRect(0, 0, 142, 22);
      sctx.fillRect(0, 818, 142, 22);
      sctx.fillStyle = 'rgba(255,255,255,0.12)';
      sctx.fillRect(0, 0, 4, 840);
      sctx.save();
      sctx.translate(71, 420);
      sctx.rotate(-Math.PI / 2);
      sctx.fillStyle = '#FFFFFF';
      sctx.font = '700 34px Anton, Impact, sans-serif';
      sctx.textAlign = 'center';
      sctx.textBaseline = 'middle';
      sctx.fillText(`${String(idx + 1).padStart(2, '0')} · ${item.t.toUpperCase()}`, 0, 0);
      sctx.restore();

      return { coverUrl: cc.toDataURL('image/png'), spineUrl: sc.toDataURL('image/png') };
    }

    const ART = ITEMS.map((it, idx) => makePosterArt(it, idx));
    const N = ITEMS.length, COPIES = 3, START = 0; // Starts focused on Petrol Bunks
    const reduce = window.matchMedia('(prefers-reduced-motion: reduce)').matches || state.prefs.reduceMotion;

    const tapes = [];
    for (let c = 0; c < COPIES; c++) ITEMS.forEach((it, i) => {
      const el = document.createElement('div');
      el.className = 'vhs-tape';
      el.innerHTML = `<div class="vhs-face sp" style="background-image:url(${ART[i].spineUrl})"></div>
        <div class="vhs-face cv" style="background-image:url(${ART[i].coverUrl})"></div>`;
      const v = c * N + i;
      el.addEventListener('pointerenter', () => { hover = v; });
      el.addEventListener('pointerleave', () => { if (hover === v) hover = -1; });
      el.addEventListener('click', () => {
        if (dragMoved) return;
        const r = rel(v, s);
        if (Math.abs(r) < 0.5) openDetail();
        else go(Math.round(T + r));
      });
      stage.appendChild(el);
      tapes.push({ el, sp: el.children[0], cv: el.children[1], v, lift: 0 });
    });

    let H = 280, ws = 48, d = 150, gap = 10, W = window.innerWidth, cy = 180, U = 360;
    const XS = [], P = 1400;
    const scl = (u) => 1 / (1 + Math.pow(Math.abs(u) / U, 1.6));
    const xsc = (u) => { const i = Math.min(XS.length - 1, (Math.abs(u) / 2) | 0); return Math.sign(u) * XS[i]; };
    const TOT = N * COPIES;
    const rel = (v, curS) => { let r = ((v - curS) % TOT + TOT) % TOT; if (r >= TOT / 2) r -= TOT; return r; };
    const B = (r) => Math.abs(r) >= 1 ? Math.sign(r) * 0.5 : (r + Math.sin(Math.PI * r) / Math.PI) / 2;
    const F = (r) => r * (ws + gap) + (d - ws + gap * 1.4) * B(r);
    const ss = (x) => x * x * (3 - 2 * x);

    function buildTimeline() {
      timeEl.querySelectorAll('.tk,.yr').forEach((e) => e.remove());
      for (let i = 0; i < N; i++) {
        const p = (i / (N - 1)) * 100;
        const t = document.createElement('span');
        t.className = 'tk';
        t.style.left = p + '%';
        timeEl.appendChild(t);
        if (i % 2 === 0 || i === N - 1) {
          const l = document.createElement('span');
          l.className = 'yr';
          l.textContent = ITEMS[i].t.split(' ')[0];
          l.style.left = p + '%';
          if (i === N - 1) l.style.transform = 'translateX(-100%)';
          timeEl.appendChild(l);
        }
      }
    }

    function measure() {
      const rect = shelf.getBoundingClientRect();
      H = Math.max(180, rect.height - 86);
      ws = H * 142 / 840;
      d = H * 474 / 900;
      gap = H * 0.035;
      W = rect.width || window.innerWidth;
      U = H * (W < 768 ? 1.05 : 1.3);
      XS.length = 0;
      let acc = 0;
      for (let u = 0; u <= U * 3; u += 2) { XS.push(acc); acc += 2 / (1 + Math.pow(u / U, 1.6)); }
      stage.style.setProperty('--ws', ws + 'px');
      stage.style.setProperty('--d', d + 'px');
      cy = rect.height / 2;
      buildTimeline();
    }

    let s = START + N, T = s, hover = -1, active = -1, dotPos = 0;
    let mx = window.innerWidth / 2, my = window.innerHeight / 2, tiltX = 0, tiltY = 0, onCover = false, isOpen = false;
    const go = (t) => { T = t; };

    measure();
    window.addEventListener('resize', measure);

    function swap(el, html, dir) {
      const olds = [...el.children], nu = document.createElement('span');
      nu.innerHTML = html;
      el.appendChild(nu);
      if (!olds.length || reduce) { olds.forEach((o) => o.remove()); return; }
      const k = { duration: 550, easing: 'cubic-bezier(.2,.8,.2,1)', fill: 'both' };
      nu.animate([{ transform: `translateY(${dir * 105}%)` }, { transform: 'translateY(0)' }], k);
      olds.forEach((old) => {
        if (old.dataset.out) return;
        old.dataset.out = 1;
        const from = getComputedStyle(old).transform;
        old.getAnimations().forEach((a) => a.cancel());
        old.animate([{ transform: from === 'none' ? 'translateY(0)' : from }, { transform: `translateY(${-dir * 105}%)` }], k).onfinish = () => old.remove();
      });
    }

    function setActive(i, dir) {
      if (i === active) return;
      active = i;
      const it = ITEMS[i];
      swap(document.getElementById('vhs-capT'), escapeHtml(it.t), dir);
      swap(document.getElementById('vhs-capS'), escapeHtml(it.sub), dir);
      swap(document.getElementById('vhs-capY'), `${String(i + 1).padStart(2, '0')} / ${N} — ${escapeHtml(it.tag)}`, dir);
    }

    document.getElementById('vhs-prev').onclick = () => go(Math.round(T) - 1);
    document.getElementById('vhs-next').onclick = () => go(Math.round(T) + 1);
    playBtn.onclick = () => openDetail();
    document.getElementById('vhs-scan-active-btn').addEventListener('click', () => triggerCategoryFromShelf(ITEMS[active >= 0 ? active : 0].key));

    function triggerCategoryFromShelf(catKey) {
      state.selectedCategories.clear();
      state.selectedCategories.add(catKey);
      document.getElementById('smart-search-input').value = '';
      renderCategories();
      syncQuickGlowBar();
      executeNearbySearch(true);
    }

    window.syncNearbyShelfCategory = (catKey) => {
      const idx = ITEMS.findIndex((it) => it.key === catKey);
      if (idx < 0 || idx === active) return;
      const base = Math.round(T);
      let r = ((idx - base) % N + N) % N;
      if (r > N / 2) r -= N;
      go(base + r);
    };

    thit.addEventListener('click', (e) => {
      const b = timeEl.getBoundingClientRect();
      const idx = Math.max(0, Math.min(N - 1, Math.round(((e.clientX - b.left) / b.width) * (N - 1))));
      const base = Math.round(T);
      let r = ((idx - base) % N + N) % N;
      if (r > N / 2) r -= N;
      go(base + r);
    });

    let dragging = false, dragMoved = false, dx0 = 0, T0 = 0, wheelTimer;
    shelf.addEventListener('pointerdown', (e) => {
      if (e.target.closest('button')) return;
      dragging = true; dragMoved = false; dx0 = e.clientX; T0 = T;
    });
    window.addEventListener('pointerup', () => {
      if (dragging) { dragging = false; T = Math.round(T); setTimeout(() => { dragMoved = false; }, 0); }
    });
    shelf.addEventListener('wheel', (e) => {
      if (isOpen) return;
      if (Math.abs(e.deltaX) > Math.abs(e.deltaY) || e.shiftKey) {
        e.preventDefault();
        T += ((Math.abs(e.deltaX) > Math.abs(e.deltaY) ? e.deltaX : e.deltaY) / (ws + gap)) * 0.5;
        clearTimeout(wheelTimer);
        wheelTimer = setTimeout(() => { T = Math.round(T); }, 160);
      }
    }, { passive: false });

    window.addEventListener('pointermove', (e) => {
      mx = e.clientX; my = e.clientY;
      if (dragging) {
        const dx = e.clientX - dx0;
        const dragThresh = e.pointerType === 'touch' ? 9 : 5;
        if (Math.abs(dx) > dragThresh) dragMoved = true;
        if (dragMoved) T = T0 - dx / (ws + gap);
      }
    });

    const BLOBS = [[150,330,0],[340,600,120],[250,120,220],[90,760,300],[400,250,360],[260,860,420],[230,470,180]];
    let inkStart = -1;
    function coverBox() {
      const tp = tapes.reduce((a, b) => Math.abs(rel(b.v, s)) < Math.abs(rel(a.v, s)) ? b : a);
      return tp.cv.getBoundingClientRect();
    }
    const clipFrom = (r) => `inset(${r.top}px ${window.innerWidth - r.right}px ${window.innerHeight - r.bottom}px ${r.left}px round 3px)`;

    function openDetail() {
      if (isOpen) return;
      isOpen = true;
      T = Math.round(T);
      const it = ITEMS[active >= 0 ? active : 0];
      const art = ART[active >= 0 ? active : 0];
      document.getElementById('vhs-dT').textContent = it.t;
      document.getElementById('vhs-dS').textContent = it.sub;
      document.getElementById('vhs-dM').textContent = `CATEGORY ${String((active >= 0 ? active : 0) + 1).padStart(2, '0')} / ${it.tag}`;
      document.getElementById('vhs-dP').textContent = it.desc;

      pimg.setAttribute('href', art.coverUrl);
      pimg.setAttribute('x', '0'); pimg.setAttribute('y', '0');
      pimg.setAttribute('width', '474'); pimg.setAttribute('height', '900');

      blobs.innerHTML = BLOBS.map(([x, y]) => `<circle cx="${x}" cy="${y}" r="0" fill="#fff"/>`).join('');
      const cr = coverBox();
      detail.classList.add('show');
      detail.animate([{ clipPath: clipFrom(cr) }, { clipPath: 'inset(0px 0px 0px 0px round 0px)' }],
        { duration: reduce ? 1 : 900, easing: 'cubic-bezier(.76,0,.18,1)', fill: 'both' });
      detail.querySelectorAll('.vhs-ln>span').forEach((el, i) => {
        el.animate([{ transform: 'translateY(110%)' }, { transform: 'translateY(0)' }],
          { duration: reduce ? 1 : 780, delay: reduce ? 0 : 480 + i * 65, easing: 'cubic-bezier(.2,.8,.2,1)', fill: 'both' });
      });
      inkStart = performance.now() + (reduce ? -5000 : 420);
      requestAnimationFrame(ink);
    }

    function ink(now) {
      const t = now - inkStart;
      [...blobs.children].forEach((c, i) => {
        const p = Math.min(1, Math.max(0, (t - BLOBS[i][2]) / 1100));
        c.setAttribute('r', (720 * (1 - Math.pow(1 - p, 3))).toFixed(1));
      });
      if (isOpen && t < 2200) requestAnimationFrame(ink);
    }

    function closeDetail(instant = false) {
      if (!isOpen) return;
      if (instant || reduce) {
        detail.classList.remove('show');
        detail.getAnimations().forEach((x) => x.cancel());
        detail.querySelectorAll('.vhs-ln>span').forEach((el) => el.getAnimations().forEach((x) => x.cancel()));
        isOpen = false;
        return;
      }
      const a = detail.animate([{ clipPath: 'inset(0px 0px 0px 0px round 0px)' }, { clipPath: clipFrom(coverBox()) }],
        { duration: 720, easing: 'cubic-bezier(.76,0,.18,1)', fill: 'both' });
      a.onfinish = () => {
        detail.classList.remove('show');
        detail.getAnimations().forEach((x) => x.cancel());
        detail.querySelectorAll('.vhs-ln>span').forEach((el) => el.getAnimations().forEach((x) => x.cancel()));
      };
      isOpen = false;
    }

    document.getElementById('vhs-close').onclick = () => closeDetail(false);
    document.getElementById('vhs-watch-scan').onclick = () => {
      const key = ITEMS[active >= 0 ? active : 0].key;
      closeDetail(true);
      triggerCategoryFromShelf(key);
    };
    window.addEventListener('keydown', (e) => {
      if (e.key === 'Escape' && isOpen) closeDetail();
    });

    let last = performance.now();
    (function frame(now) {
      const dt = Math.min(0.05, (now - last) / 1000);
      last = now;
      const k = reduce ? 1 : 1 - Math.exp(-dt * (dragging ? 18 : 5.2));
      s += (T - s) * k;
      if (Math.abs(T - s) < 1e-4) s = T;
      if (s > TOT * 4 || s < -TOT * 4) { const sh = Math.round(s / TOT) * TOT; s -= sh; T -= sh; }

      const ai = ((Math.round(s) % N) + N) % N;
      if (ai !== active) setActive(ai, Math.sign(T - s) || 1);

      const targetDot = (ai / (N - 1)) * 100;
      dotPos += (targetDot - dotPos) * (1 - Math.exp(-dt * 12));
      tdot.style.left = dotPos + '%';

      const sRect = shelf.getBoundingClientRect();
      const sCenterX = sRect.left + sRect.width / 2;
      const sCenterY = sRect.top + sRect.height / 2;
      const ka = 1 - Math.exp(-dt * 7);
      const coverHalf = d * 0.55;
      onCover = !isOpen && Math.abs(mx - sCenterX) < coverHalf && Math.abs(my - sCenterY) < H * 0.55 && Math.abs(T - s) < 0.3;
      tiltY += ((onCover ? ((mx - sCenterX) / coverHalf) * 8 : ((mx - sCenterX) / Math.max(1, W)) * 4) - tiltY) * ka;
      tiltX += ((onCover ? -((my - sCenterY) / (H / 2)) * 5 : 0) - tiltX) * ka;

      for (const tp of tapes) {
        const r = rel(tp.v, s), ar = Math.abs(r);
        const o = ss(Math.max(0, 1 - ar));
        const u = F(r);
        if (Math.abs(u) > U * 1.95) { tp.el.style.visibility = 'hidden'; continue; }
        tp.el.style.visibility = '';
        const lift = tp.v === hover && ar > 0.5 && !isOpen ? 1 : 0;
        tp.lift += (lift - tp.lift) * (reduce ? 1 : 1 - Math.exp(-dt * 12));
        const sc = scl(u), kScale = 1 / sc;
        const z = P * (1 - kScale) + o * H * 0.1;
        const x = xsc(u) * kScale;
        const y = (H * 0.5 * (1 - sc) * 0.42 + o * H * 0.012 - tp.lift * H * 0.05) * kScale;
        const rotY = Math.sign(u) * Math.min(1, Math.abs(u) / U) * 26 * (1 - o) - 90 * o + tiltY * o;
        const rotX = tiltX * o;
        tp.el.style.transform = `translate3d(${x}px,${y}px,${z}px) rotateX(${rotX}deg) rotateY(${rotY}deg)`;
        tp.el.style.zIndex = String(Math.round(3000 + z));
        tp.sp.style.setProperty('--shade', Math.min(0.6, o * 0.55 + (1 - sc) * 0.32).toFixed(3));
        tp.cv.style.setProperty('--shade', ((1 - o) * 0.82).toFixed(3));
      }

      const settle = ss(Math.max(0, 1 - Math.abs(T - s) * 3));
      playBtn.style.left = (sRect.width / 2 - d * 0.5 - 6) + 'px';
      playBtn.style.top = (cy + H * 0.36) + 'px';
      playBtn.style.transform = `scale(${isOpen ? 0 : settle})`;

      requestAnimationFrame(frame);
    })(performance.now());
  }

  /* =========================================================
     15. BOOTSTRAP
  ========================================================= */
  initSettings();
  renderCategories();
  initNearbyShelf();
  initMap();
  resizePortalCanvases();
  refreshProfileDiagnostics();
  startPreloader();
})();
</script>
</body>
</html>
"""


init_db()

if __name__ == "__main__":
    host = os.environ.get("HOST", "127.0.0.1")
    port = int(os.environ.get("PORT", "5000"))
    print(f"GEOINTEL Location Intelligence running at http://{host}:{port}")
    app.run(host=host, port=port, debug=False)
