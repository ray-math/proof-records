import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange985Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange985Table : List Erdos1011PriceWitness := [
  ⟨985, 1, 6, 4, 42⟩,
  ⟨985, 8, 6, 4, 42⟩,
  ⟨985, 9, 4, 6, 72⟩,
  ⟨985, 16, 6, 6, 42⟩,
  ⟨985, 64, 6, 6, 42⟩,
  ⟨985, 65, 4, 6, 72⟩,
  ⟨985, 72, 4, 6, 72⟩,
  ⟨985, 73, 4, 6, 88⟩,
  ⟨985, 80, 4, 6, 72⟩,
  ⟨985, 128, 6, 6, 42⟩,
  ⟨985, 129, 4, 6, 72⟩,
  ⟨985, 136, 4, 6, 72⟩,
  ⟨985, 137, 4, 6, 88⟩,
  ⟨985, 144, 4, 6, 72⟩,
  ⟨985, 192, 4, 6, 72⟩,
  ⟨985, 193, 4, 8, 88⟩,
  ⟨985, 200, 4, 8, 88⟩,
  ⟨985, 201, 4, 8, 98⟩,
  ⟨985, 208, 4, 8, 88⟩,
  ⟨985, 256, 6, 6, 42⟩,
  ⟨985, 257, 4, 6, 72⟩,
  ⟨985, 264, 4, 6, 72⟩,
  ⟨985, 265, 4, 6, 88⟩,
  ⟨985, 272, 4, 6, 72⟩,
  ⟨985, 320, 4, 6, 72⟩,
  ⟨985, 321, 4, 8, 88⟩,
  ⟨985, 328, 4, 8, 88⟩,
  ⟨985, 329, 4, 8, 98⟩,
  ⟨985, 336, 4, 8, 88⟩,
  ⟨985, 384, 4, 6, 72⟩,
  ⟨985, 385, 4, 8, 88⟩,
  ⟨985, 392, 4, 8, 88⟩,
  ⟨985, 393, 4, 8, 98⟩,
  ⟨985, 400, 4, 8, 88⟩,
  ⟨985, 448, 4, 8, 88⟩,
  ⟨985, 449, 4, 10, 100⟩,
  ⟨985, 456, 4, 10, 100⟩,
  ⟨985, 457, 4, 10, 104⟩,
  ⟨985, 464, 4, 10, 100⟩,
  ⟨985, 512, 6, 6, 42⟩,
  ⟨985, 513, 4, 6, 72⟩,
  ⟨985, 520, 4, 6, 72⟩,
  ⟨985, 521, 4, 6, 88⟩,
  ⟨985, 528, 4, 6, 72⟩,
  ⟨985, 576, 4, 6, 72⟩,
  ⟨985, 577, 4, 8, 88⟩,
  ⟨985, 584, 4, 8, 88⟩,
  ⟨985, 585, 4, 8, 98⟩,
  ⟨985, 592, 4, 8, 88⟩,
  ⟨985, 640, 4, 6, 72⟩,
  ⟨985, 641, 4, 8, 88⟩,
  ⟨985, 648, 4, 8, 88⟩,
  ⟨985, 649, 4, 8, 98⟩,
  ⟨985, 656, 4, 8, 88⟩,
  ⟨985, 704, 4, 8, 88⟩,
  ⟨985, 705, 4, 10, 100⟩,
  ⟨985, 712, 4, 10, 100⟩,
  ⟨985, 713, 4, 10, 104⟩,
  ⟨985, 720, 4, 10, 100⟩,
  ⟨985, 768, 4, 6, 72⟩,
  ⟨985, 769, 4, 8, 88⟩,
  ⟨985, 776, 4, 8, 88⟩,
  ⟨985, 777, 4, 8, 98⟩,
  ⟨985, 784, 4, 8, 88⟩,
  ⟨985, 832, 4, 8, 88⟩,
  ⟨985, 833, 4, 10, 100⟩,
  ⟨985, 840, 4, 10, 100⟩,
  ⟨985, 841, 4, 10, 104⟩,
  ⟨985, 848, 4, 10, 100⟩,
  ⟨985, 896, 4, 8, 88⟩,
  ⟨985, 897, 4, 10, 100⟩,
  ⟨985, 904, 4, 10, 100⟩,
  ⟨985, 905, 4, 10, 104⟩,
  ⟨985, 912, 4, 10, 100⟩,
  ⟨985, 960, 4, 10, 100⟩,
  ⟨985, 961, 2, 12, 104⟩,
  ⟨985, 968, 2, 12, 104⟩,
  ⟨985, 969, 2, 12, 104⟩,
  ⟨985, 976, 2, 12, 102⟩]

theorem erdos1011PriceS10A7L5EdgeRange985Keys : erdos1011PriceS10A7L5EdgeRange985Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange985Domain 985 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange985Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange985Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange985 {R J : Nat}
    (hR : 985 ≤ R ∧ R < 986) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange985Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange985Keys erdos1011PriceS10A7L5EdgeRange985Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange985
