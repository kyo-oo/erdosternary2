# Query the OEIS JSON API with a text query; print compact results (id, name, data) only.
import sys, json, urllib.request, urllib.parse
q = sys.argv[1]
url = "https://oeis.org/search?" + urllib.parse.urlencode({"q": q, "fmt": "json", "n": 12})
req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) research-bot"})
d = json.load(urllib.request.urlopen(req, timeout=40))
print("QUERY:", q, "| count:", len(d))
for e in d:
    print(" A%06d | %s | %s" % (e["number"], e["name"][:90], e["data"][:70]))
