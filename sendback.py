import sys
import json

arg = sys.argv[1].rstrip().lstrip()
print(json.dumps(arg))