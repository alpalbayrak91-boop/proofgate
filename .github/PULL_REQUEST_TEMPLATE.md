## Summary
Briefly describe what this pull request changes and why.

## Verification
- [ ] `python -W error::DeprecationWarning -m unittest discover -s tests -v`
- [ ] Zero bare `assert` statements for runtime invariants (`python3 -O` safe)
