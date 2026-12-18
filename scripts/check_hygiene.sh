#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

# Strip line comments and reject forbidden keywords everywhere else, including
# block comments. Report the original file and line for each match.
find StreamLib.lean StreamLib -type f -name '*.lean' -exec awk '
    {
        sub(/--.*/, "")
        if ($0 ~ /(^|[^[:alnum:]_])(sorry|admit|native_decide|implemented_by)([^[:alnum:]_]|$)/ ||
            $0 ~ /(^|[^[:alnum:]_])axiom([[:space:]]|$)/ ||
            $0 ~ /@\[[[:space:]]*extern/) {
            printf "%s:%d: %s\n", FILENAME, FNR, $0
            failed = 1
        }
    }
    END { exit failed }
' {} +
echo 'Proof hygiene check passed.'
