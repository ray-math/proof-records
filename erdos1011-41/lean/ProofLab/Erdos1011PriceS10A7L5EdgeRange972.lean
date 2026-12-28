import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange972Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange972Table : List Erdos1011PriceWitness := [
  ⟨972, 4, 6, 6, 44⟩,
  ⟨972, 8, 6, 6, 44⟩,
  ⟨972, 64, 6, 6, 44⟩,
  ⟨972, 68, 6, 8, 70⟩,
  ⟨972, 72, 6, 8, 70⟩,
  ⟨972, 128, 6, 6, 44⟩,
  ⟨972, 132, 6, 8, 70⟩,
  ⟨972, 136, 6, 8, 70⟩,
  ⟨972, 192, 6, 8, 70⟩,
  ⟨972, 196, 6, 8, 88⟩,
  ⟨972, 200, 6, 8, 88⟩,
  ⟨972, 256, 6, 6, 44⟩,
  ⟨972, 260, 6, 8, 70⟩,
  ⟨972, 264, 6, 8, 70⟩,
  ⟨972, 320, 6, 8, 70⟩,
  ⟨972, 324, 6, 8, 88⟩,
  ⟨972, 328, 6, 8, 88⟩,
  ⟨972, 384, 6, 8, 70⟩,
  ⟨972, 388, 6, 8, 88⟩,
  ⟨972, 392, 6, 8, 88⟩,
  ⟨972, 448, 4, 10, 88⟩,
  ⟨972, 452, 4, 10, 94⟩,
  ⟨972, 456, 4, 10, 94⟩,
  ⟨972, 512, 6, 6, 44⟩,
  ⟨972, 516, 6, 8, 70⟩,
  ⟨972, 520, 6, 8, 70⟩,
  ⟨972, 576, 6, 8, 70⟩,
  ⟨972, 580, 6, 8, 88⟩,
  ⟨972, 584, 6, 8, 88⟩,
  ⟨972, 640, 6, 8, 70⟩,
  ⟨972, 644, 6, 8, 88⟩,
  ⟨972, 648, 6, 8, 88⟩,
  ⟨972, 704, 4, 10, 88⟩,
  ⟨972, 708, 4, 10, 94⟩,
  ⟨972, 712, 4, 10, 94⟩,
  ⟨972, 768, 6, 8, 70⟩,
  ⟨972, 772, 6, 8, 88⟩,
  ⟨972, 776, 6, 8, 88⟩,
  ⟨972, 832, 4, 10, 88⟩,
  ⟨972, 836, 4, 10, 94⟩,
  ⟨972, 840, 4, 10, 94⟩,
  ⟨972, 896, 4, 10, 88⟩,
  ⟨972, 900, 4, 10, 94⟩,
  ⟨972, 904, 4, 10, 94⟩,
  ⟨972, 960, 4, 12, 90⟩,
  ⟨972, 964, 2, 12, 90⟩,
  ⟨972, 968, 2, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange972Keys : erdos1011PriceS10A7L5EdgeRange972Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange972Domain 972 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange972Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange972Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange972 {R J : Nat}
    (hR : 972 ≤ R ∧ R < 973) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange972Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange972Keys erdos1011PriceS10A7L5EdgeRange972Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange972
