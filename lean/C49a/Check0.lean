module

public import C49a.CheckBase

@[expose] public section

namespace C49aSunflower.Proof

theorem checkOrdered_shard000 : checkOrderedShard 0 = true := by decide +kernel
theorem checkOrdered_shard001 : checkOrderedShard 1 = true := by decide +kernel
theorem checkOrdered_shard002 : checkOrderedShard 2 = true := by decide +kernel
theorem checkOrdered_shard003 : checkOrderedShard 3 = true := by decide +kernel
theorem checkOrdered_shard004 : checkOrderedShard 4 = true := by decide +kernel
theorem checkOrdered_shard005 : checkOrderedShard 5 = true := by decide +kernel
theorem checkOrdered_shard006 : checkOrderedShard 6 = true := by decide +kernel
theorem checkOrdered_shard007 : checkOrderedShard 7 = true := by decide +kernel

end C49aSunflower.Proof
