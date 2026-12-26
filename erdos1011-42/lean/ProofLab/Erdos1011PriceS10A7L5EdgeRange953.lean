import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange953Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange953Table : List Erdos1011PriceWitness := [
  ⟨953, 1, 6, 4, 42⟩,
  ⟨953, 8, 6, 4, 42⟩,
  ⟨953, 9, 4, 6, 72⟩,
  ⟨953, 16, 6, 6, 42⟩,
  ⟨953, 32, 6, 6, 42⟩,
  ⟨953, 33, 4, 6, 72⟩,
  ⟨953, 40, 4, 6, 72⟩,
  ⟨953, 41, 4, 6, 88⟩,
  ⟨953, 48, 4, 6, 72⟩,
  ⟨953, 128, 6, 6, 42⟩,
  ⟨953, 129, 4, 6, 72⟩,
  ⟨953, 136, 4, 6, 72⟩,
  ⟨953, 137, 4, 6, 88⟩,
  ⟨953, 144, 4, 6, 72⟩,
  ⟨953, 160, 4, 6, 72⟩,
  ⟨953, 161, 4, 8, 88⟩,
  ⟨953, 168, 4, 8, 88⟩,
  ⟨953, 169, 4, 8, 98⟩,
  ⟨953, 176, 4, 8, 88⟩,
  ⟨953, 256, 6, 6, 42⟩,
  ⟨953, 257, 4, 6, 72⟩,
  ⟨953, 264, 4, 6, 72⟩,
  ⟨953, 265, 4, 6, 88⟩,
  ⟨953, 272, 4, 6, 72⟩,
  ⟨953, 288, 4, 6, 72⟩,
  ⟨953, 289, 4, 8, 88⟩,
  ⟨953, 296, 4, 8, 88⟩,
  ⟨953, 297, 4, 8, 98⟩,
  ⟨953, 304, 4, 8, 88⟩,
  ⟨953, 384, 4, 6, 72⟩,
  ⟨953, 385, 4, 8, 88⟩,
  ⟨953, 392, 4, 8, 88⟩,
  ⟨953, 393, 4, 8, 98⟩,
  ⟨953, 400, 4, 8, 88⟩,
  ⟨953, 416, 4, 8, 88⟩,
  ⟨953, 417, 4, 10, 100⟩,
  ⟨953, 424, 4, 10, 100⟩,
  ⟨953, 425, 4, 10, 104⟩,
  ⟨953, 432, 4, 10, 100⟩,
  ⟨953, 512, 6, 6, 42⟩,
  ⟨953, 513, 4, 6, 72⟩,
  ⟨953, 520, 4, 6, 72⟩,
  ⟨953, 521, 4, 6, 88⟩,
  ⟨953, 528, 4, 6, 72⟩,
  ⟨953, 544, 4, 6, 72⟩,
  ⟨953, 545, 4, 8, 88⟩,
  ⟨953, 552, 4, 8, 88⟩,
  ⟨953, 553, 4, 8, 98⟩,
  ⟨953, 560, 4, 8, 88⟩,
  ⟨953, 640, 4, 6, 72⟩,
  ⟨953, 641, 4, 8, 88⟩,
  ⟨953, 648, 4, 8, 88⟩,
  ⟨953, 649, 4, 8, 98⟩,
  ⟨953, 656, 4, 8, 88⟩,
  ⟨953, 672, 4, 8, 88⟩,
  ⟨953, 673, 4, 10, 100⟩,
  ⟨953, 680, 4, 10, 100⟩,
  ⟨953, 681, 4, 10, 104⟩,
  ⟨953, 688, 4, 10, 100⟩,
  ⟨953, 768, 4, 6, 72⟩,
  ⟨953, 769, 4, 8, 88⟩,
  ⟨953, 776, 4, 8, 88⟩,
  ⟨953, 777, 4, 8, 98⟩,
  ⟨953, 784, 4, 8, 88⟩,
  ⟨953, 800, 4, 8, 88⟩,
  ⟨953, 801, 4, 10, 100⟩,
  ⟨953, 808, 4, 10, 100⟩,
  ⟨953, 809, 4, 10, 104⟩,
  ⟨953, 816, 4, 10, 100⟩,
  ⟨953, 896, 4, 8, 88⟩,
  ⟨953, 897, 4, 10, 100⟩,
  ⟨953, 904, 4, 10, 100⟩,
  ⟨953, 905, 4, 10, 104⟩,
  ⟨953, 912, 4, 10, 100⟩,
  ⟨953, 928, 4, 10, 100⟩,
  ⟨953, 929, 2, 12, 104⟩,
  ⟨953, 936, 2, 12, 104⟩,
  ⟨953, 937, 2, 12, 104⟩,
  ⟨953, 944, 2, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange953Keys : erdos1011PriceS10A7L5EdgeRange953Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange953Domain 953 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange953Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange953Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange953 {R J : Nat}
    (hR : 953 ≤ R ∧ R < 954) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange953Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange953Keys erdos1011PriceS10A7L5EdgeRange953Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange953
