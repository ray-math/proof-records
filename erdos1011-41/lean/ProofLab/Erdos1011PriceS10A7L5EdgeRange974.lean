import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange974Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange974Table : List Erdos1011PriceWitness := [
  ⟨974, 2, 6, 4, 42⟩,
  ⟨974, 4, 6, 6, 42⟩,
  ⟨974, 8, 6, 4, 42⟩,
  ⟨974, 10, 4, 6, 72⟩,
  ⟨974, 64, 6, 6, 42⟩,
  ⟨974, 66, 4, 6, 72⟩,
  ⟨974, 68, 4, 6, 72⟩,
  ⟨974, 72, 4, 6, 72⟩,
  ⟨974, 74, 4, 6, 88⟩,
  ⟨974, 128, 6, 6, 42⟩,
  ⟨974, 130, 4, 6, 72⟩,
  ⟨974, 132, 4, 6, 72⟩,
  ⟨974, 136, 4, 6, 72⟩,
  ⟨974, 138, 4, 6, 88⟩,
  ⟨974, 192, 4, 6, 72⟩,
  ⟨974, 194, 4, 8, 88⟩,
  ⟨974, 196, 4, 8, 88⟩,
  ⟨974, 200, 4, 8, 88⟩,
  ⟨974, 202, 4, 8, 98⟩,
  ⟨974, 256, 6, 6, 42⟩,
  ⟨974, 258, 4, 6, 72⟩,
  ⟨974, 260, 4, 6, 72⟩,
  ⟨974, 264, 4, 6, 72⟩,
  ⟨974, 266, 4, 6, 88⟩,
  ⟨974, 320, 4, 6, 72⟩,
  ⟨974, 322, 4, 8, 88⟩,
  ⟨974, 324, 4, 8, 88⟩,
  ⟨974, 328, 4, 8, 88⟩,
  ⟨974, 330, 4, 8, 98⟩,
  ⟨974, 384, 4, 6, 72⟩,
  ⟨974, 386, 4, 8, 88⟩,
  ⟨974, 388, 4, 8, 88⟩,
  ⟨974, 392, 4, 8, 88⟩,
  ⟨974, 394, 4, 8, 98⟩,
  ⟨974, 448, 4, 8, 88⟩,
  ⟨974, 450, 4, 10, 100⟩,
  ⟨974, 452, 4, 10, 100⟩,
  ⟨974, 456, 4, 10, 100⟩,
  ⟨974, 458, 4, 10, 104⟩,
  ⟨974, 512, 6, 6, 42⟩,
  ⟨974, 514, 4, 6, 72⟩,
  ⟨974, 516, 4, 6, 72⟩,
  ⟨974, 520, 4, 6, 72⟩,
  ⟨974, 522, 4, 6, 88⟩,
  ⟨974, 576, 4, 6, 72⟩,
  ⟨974, 578, 4, 8, 88⟩,
  ⟨974, 580, 4, 8, 88⟩,
  ⟨974, 584, 4, 8, 88⟩,
  ⟨974, 586, 4, 8, 98⟩,
  ⟨974, 640, 4, 6, 72⟩,
  ⟨974, 642, 4, 8, 88⟩,
  ⟨974, 644, 4, 8, 88⟩,
  ⟨974, 648, 4, 8, 88⟩,
  ⟨974, 650, 4, 8, 98⟩,
  ⟨974, 704, 4, 8, 88⟩,
  ⟨974, 706, 4, 10, 100⟩,
  ⟨974, 708, 4, 10, 100⟩,
  ⟨974, 712, 4, 10, 100⟩,
  ⟨974, 714, 4, 10, 104⟩,
  ⟨974, 768, 4, 6, 72⟩,
  ⟨974, 770, 4, 8, 88⟩,
  ⟨974, 772, 4, 8, 88⟩,
  ⟨974, 776, 4, 8, 88⟩,
  ⟨974, 778, 4, 8, 98⟩,
  ⟨974, 832, 4, 8, 88⟩,
  ⟨974, 834, 4, 10, 100⟩,
  ⟨974, 836, 4, 10, 100⟩,
  ⟨974, 840, 4, 10, 100⟩,
  ⟨974, 842, 4, 10, 104⟩,
  ⟨974, 896, 4, 8, 88⟩,
  ⟨974, 898, 4, 10, 100⟩,
  ⟨974, 900, 4, 10, 100⟩,
  ⟨974, 904, 4, 10, 100⟩,
  ⟨974, 906, 4, 10, 104⟩,
  ⟨974, 960, 4, 10, 100⟩,
  ⟨974, 962, 2, 12, 104⟩,
  ⟨974, 964, 2, 12, 102⟩,
  ⟨974, 968, 2, 12, 104⟩,
  ⟨974, 970, 2, 12, 104⟩]

theorem erdos1011PriceS10A7L5EdgeRange974Keys : erdos1011PriceS10A7L5EdgeRange974Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange974Domain 974 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange974Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange974Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange974 {R J : Nat}
    (hR : 974 ≤ R ∧ R < 975) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange974Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange974Keys erdos1011PriceS10A7L5EdgeRange974Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange974
