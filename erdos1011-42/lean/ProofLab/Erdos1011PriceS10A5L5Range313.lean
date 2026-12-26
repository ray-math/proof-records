import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range313Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range313Table : List Erdos1011PriceWitness := [
  ⟨313, 1, 10, 8, 50⟩,
  ⟨313, 8, 10, 8, 50⟩,
  ⟨313, 9, 8, 10, 80⟩,
  ⟨313, 16, 10, 10, 50⟩,
  ⟨313, 32, 10, 10, 50⟩,
  ⟨313, 33, 8, 10, 78⟩,
  ⟨313, 40, 8, 10, 78⟩,
  ⟨313, 41, 8, 10, 86⟩,
  ⟨313, 48, 8, 10, 76⟩,
  ⟨313, 256, 10, 10, 50⟩,
  ⟨313, 257, 8, 10, 78⟩,
  ⟨313, 264, 8, 10, 78⟩,
  ⟨313, 265, 8, 10, 86⟩,
  ⟨313, 272, 8, 10, 76⟩,
  ⟨313, 288, 8, 10, 76⟩,
  ⟨313, 289, 8, 10, 84⟩,
  ⟨313, 296, 8, 10, 84⟩,
  ⟨313, 297, 8, 10, 76⟩,
  ⟨313, 304, 8, 10, 82⟩,
  ⟨314, 2, 10, 6, 48⟩,
  ⟨314, 8, 10, 8, 50⟩,
  ⟨314, 10, 10, 8, 80⟩,
  ⟨314, 16, 10, 8, 50⟩,
  ⟨314, 18, 10, 8, 80⟩,
  ⟨314, 32, 10, 10, 50⟩,
  ⟨314, 34, 10, 10, 80⟩,
  ⟨314, 40, 8, 10, 80⟩,
  ⟨314, 42, 8, 10, 90⟩,
  ⟨314, 48, 8, 10, 80⟩,
  ⟨314, 50, 8, 10, 90⟩,
  ⟨314, 256, 10, 10, 50⟩,
  ⟨314, 258, 10, 10, 80⟩,
  ⟨314, 264, 8, 10, 80⟩,
  ⟨314, 266, 8, 10, 90⟩,
  ⟨314, 272, 8, 10, 80⟩,
  ⟨314, 274, 8, 10, 90⟩,
  ⟨314, 288, 8, 10, 72⟩,
  ⟨314, 290, 8, 10, 82⟩,
  ⟨314, 296, 6, 10, 80⟩,
  ⟨314, 298, 8, 10, 74⟩,
  ⟨314, 304, 6, 10, 80⟩,
  ⟨314, 306, 8, 10, 74⟩,
  ⟨315, 1, 8, 8, 56⟩,
  ⟨315, 2, 8, 6, 56⟩,
  ⟨315, 8, 8, 6, 56⟩,
  ⟨315, 9, 8, 8, 90⟩,
  ⟨315, 10, 8, 8, 90⟩,
  ⟨315, 16, 8, 8, 56⟩,
  ⟨315, 18, 8, 8, 90⟩,
  ⟨315, 32, 8, 8, 56⟩,
  ⟨315, 33, 8, 10, 88⟩,
  ⟨315, 34, 8, 8, 90⟩,
  ⟨315, 40, 8, 8, 90⟩,
  ⟨315, 41, 8, 10, 106⟩,
  ⟨315, 42, 8, 10, 108⟩,
  ⟨315, 48, 8, 10, 88⟩,
  ⟨315, 50, 8, 10, 106⟩,
  ⟨315, 256, 8, 8, 56⟩,
  ⟨315, 257, 8, 10, 88⟩,
  ⟨315, 258, 8, 8, 90⟩,
  ⟨315, 264, 8, 8, 90⟩,
  ⟨315, 265, 8, 10, 106⟩,
  ⟨315, 266, 8, 10, 108⟩,
  ⟨315, 272, 8, 10, 88⟩,
  ⟨315, 274, 8, 10, 106⟩,
  ⟨315, 288, 8, 10, 88⟩,
  ⟨315, 289, 6, 10, 100⟩,
  ⟨315, 290, 8, 10, 106⟩,
  ⟨315, 296, 8, 10, 106⟩,
  ⟨315, 297, 6, 10, 102⟩,
  ⟨315, 298, 8, 10, 108⟩,
  ⟨315, 304, 6, 10, 100⟩,
  ⟨315, 306, 6, 10, 102⟩]

theorem erdos1011PriceS10A5L5Range313Keys : erdos1011PriceS10A5L5Range313Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range313Domain 313 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range313Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range313Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range313 {R J : Nat}
    (hR : 313 ≤ R ∧ R < 316) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range313Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range313Keys erdos1011PriceS10A5L5Range313Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range313
