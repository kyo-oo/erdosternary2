# Fetch a URL with curl (download dir given by argv[2]) and print the HTML-stripped text, optionally around a keyword.
import sys, re, html, subprocess, os
url, outdir, key = sys.argv[1], sys.argv[2], (sys.argv[3] if len(sys.argv) > 3 else None)
width = int(sys.argv[4]) if len(sys.argv) > 4 else 900
os.makedirs(outdir, exist_ok=True)
raw = subprocess.run(["curl", "-sS", "-L", "-m", "60", "-A", "Mozilla/5.0 (X11; Linux x86_64) research-bot", url], capture_output=True).stdout.decode("utf-8", "ignore")
s = re.sub(r"<script.*?</script>|<style.*?</style>", "", raw, flags=re.S)
t = html.unescape(re.sub(r"<[^>]+>", " ", s)); t = re.sub(r"\s+", " ", t)
print("LEN", len(t))
if key:
    for m in list(re.finditer(re.escape(key), t))[:3]:
        print("...", t[max(0, m.start() - width // 2): m.start() + width // 2], "...\n")
else:
    print(t[:width])
