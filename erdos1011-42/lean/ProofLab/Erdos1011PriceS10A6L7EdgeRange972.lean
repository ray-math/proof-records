import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange972Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange972Table : List Erdos1011PriceWitness := [
  ⟨972, 4, 6, 6, 36⟩,
  ⟨972, 8, 6, 6, 36⟩,
  ⟨972, 64, 6, 4, 36⟩,
  ⟨972, 68, 6, 6, 60⟩,
  ⟨972, 72, 6, 6, 60⟩,
  ⟨972, 128, 6, 6, 36⟩,
  ⟨972, 132, 6, 6, 64⟩,
  ⟨972, 136, 6, 6, 64⟩,
  ⟨972, 192, 6, 6, 62⟩,
  ⟨972, 196, 6, 8, 78⟩,
  ⟨972, 200, 6, 8, 78⟩,
  ⟨972, 256, 6, 6, 36⟩,
  ⟨972, 260, 6, 6, 64⟩,
  ⟨972, 264, 6, 6, 64⟩,
  ⟨972, 320, 6, 6, 62⟩,
  ⟨972, 324, 6, 8, 78⟩,
  ⟨972, 328, 6, 8, 78⟩,
  ⟨972, 384, 6, 8, 64⟩,
  ⟨972, 388, 4, 8, 78⟩,
  ⟨972, 392, 4, 8, 78⟩,
  ⟨972, 448, 4, 8, 78⟩,
  ⟨972, 452, 4, 8, 84⟩,
  ⟨972, 456, 4, 8, 84⟩,
  ⟨972, 512, 6, 6, 36⟩,
  ⟨972, 516, 6, 6, 64⟩,
  ⟨972, 520, 6, 6, 64⟩,
  ⟨972, 576, 6, 6, 62⟩,
  ⟨972, 580, 6, 8, 78⟩,
  ⟨972, 584, 6, 8, 78⟩,
  ⟨972, 640, 6, 8, 64⟩,
  ⟨972, 644, 4, 8, 78⟩,
  ⟨972, 648, 4, 8, 78⟩,
  ⟨972, 704, 4, 8, 78⟩,
  ⟨972, 708, 4, 8, 84⟩,
  ⟨972, 712, 4, 8, 84⟩,
  ⟨972, 768, 6, 8, 64⟩,
  ⟨972, 772, 4, 8, 78⟩,
  ⟨972, 776, 4, 8, 78⟩,
  ⟨972, 832, 4, 8, 78⟩,
  ⟨972, 836, 4, 8, 84⟩,
  ⟨972, 840, 4, 8, 84⟩,
  ⟨972, 896, 4, 10, 76⟩,
  ⟨972, 900, 3, 10, 82⟩,
  ⟨972, 904, 3, 10, 82⟩,
  ⟨972, 960, 4, 10, 82⟩,
  ⟨972, 964, 2, 10, 82⟩,
  ⟨972, 968, 2, 10, 82⟩]

theorem erdos1011PriceS10A6L7EdgeRange972Keys : erdos1011PriceS10A6L7EdgeRange972Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange972Domain 972 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange972Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange972Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange972 {R J : Nat}
    (hR : 972 ≤ R ∧ R < 973) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange972Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange972Keys erdos1011PriceS10A6L7EdgeRange972Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange972
