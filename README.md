# GEOINTEL — Smart Nearby Services & Live Navigation

Single-file Python Flask + embedded HTML/CSS/JS location intelligence and live navigation platform powered by OpenStreetMap, Overpass API, Nominatim, OSRM, Leaflet, Chart.js, Browser Geolocation, and SQLite.

## Architecture

The entire application—Flask backend, API endpoints, SQLite initialization (`geointel_history.db` created automatically on startup), HTML, CSS, JavaScript, and portal animations—is contained in a single file:

- [`app.py`](app.py)

## Features

- **Live GPS & Manual Geocoding**: Browser `getCurrentPosition()` / `watchPosition()` with reverse geocoding and Nominatim fallback search.
- **Smart Nearby Discovery**: Natural-language query parsing across 12 OpenStreetMap categories (Hospitals, Petrol Bunks, Service Centers, Restaurants, Hotels, Pharmacies, ATMs, Banks, Police Stations, Bus Stations, Railway Stations, Shopping Centers) with configurable radius (`1 km` – `20 km`).
- **Interactive Live Map & Navigation**: Glowing Leaflet markers, marker clustering, touch/hover route previews, animated OSRM driving/walking/cycling routes, off-route detection, Google Maps fallback, and fullscreen portal navigation HUD.
- **Analytics & History**: Real-time Chart.js metrics computed from search results plus optional SQLite search and destination history.
- **Mobile Optimized**: Responsive bottom navigation dock, horizontal chip rails, and touch-friendly map & 3D carousel controls.

## Quick Start

```bash
pip install -r requirements.txt
python app.py
```

Open `http://127.0.0.1:5000` in your browser.

> **LAN / Mobile testing:** Run `HOST=0.0.0.0 python app.py` (PowerShell: `$env:HOST="0.0.0.0"; python app.py`). Note that browser GPS requires `localhost` or HTTPS; use Manual Search over plain HTTP.

## API Endpoints

- `GET /` — Serves the embedded web application
- `GET /api/nearby` — Queries Overpass / Nominatim for nearby places and analytics
- `GET /api/geocode` — Forward geocodes manual location queries
- `GET /api/reverse-geocode` — Reverse geocodes coordinates into addresses
- `GET /api/route` — Computes OSRM route geometry, distance, duration, and steps
- `GET / POST / DELETE /api/history` — Manages SQLite search & navigation history
