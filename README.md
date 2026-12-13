# Verifying the x-fast Trie in Lean

A Lean 4 formalization of the core of the x-fast trie, a data structure for
predecessor search over n integers from [0, U-1] in O(log log U) time
(COS 326 final project, based on COS 423).

Each key is a w-bit string (`List Bool`), and each level of the trie is modeled
as a table of the length-n prefixes of the stored keys. The following are
proved:

- **Lookup correctness:** a prefix is in level n's table if and only if some stored
  key has it as its length-n prefix.
- **Closure under shortening (`prefix_mono`):** if x's length-n prefix is stored,
  so is every shorter prefix. This is what makes binary search over the
  levels valid.
- **Space:** all w + 1 levels hold exactly (w + 1) · |S| entries, i.e. O(n log U),
  and inserting a key adds one prefix to each level.
- **Binary search (`binSearch_correct`):** the search over levels finds the
  deepest level whose table contains x's prefix (the lowest common ancestor
  level). The fuel f in `bs` bounds the number of lookups.

Not covered: the min/max leaf pointer step of predecessor search, deletion
and successor, and a real hash map (lookup is list membership).

The code is in `XFastTrie.lean`. The write-up is in the report.
