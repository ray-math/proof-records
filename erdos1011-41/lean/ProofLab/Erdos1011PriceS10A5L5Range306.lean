import ProofLab.Erdos1011PriceS10A5L5Base

def erdos1011PriceS10A5L5Range306Domain : List Nat := (erdos1011CapUniverse 10 5 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L5Range306Table : List Erdos1011PriceWitness := [
  ⟨306, 2, 10, 8, 40⟩,
  ⟨306, 16, 10, 8, 40⟩,
  ⟨306, 18, 10, 10, 60⟩,
  ⟨306, 32, 10, 10, 40⟩,
  ⟨306, 34, 10, 10, 60⟩,
  ⟨306, 48, 10, 10, 60⟩,
  ⟨306, 50, 10, 10, 60⟩,
  ⟨306, 256, 10, 10, 40⟩,
  ⟨306, 258, 10, 10, 60⟩,
  ⟨306, 272, 10, 10, 60⟩,
  ⟨306, 274, 10, 10, 60⟩,
  ⟨306, 288, 8, 10, 56⟩,
  ⟨306, 290, 8, 10, 56⟩,
  ⟨306, 304, 8, 10, 56⟩,
  ⟨306, 306, 0, 10, 40⟩,
  ⟨307, 1, 10, 10, 50⟩,
  ⟨307, 2, 10, 8, 50⟩,
  ⟨307, 16, 10, 8, 50⟩,
  ⟨307, 18, 8, 10, 80⟩,
  ⟨307, 32, 10, 10, 50⟩,
  ⟨307, 33, 8, 10, 76⟩,
  ⟨307, 34, 8, 10, 78⟩,
  ⟨307, 48, 8, 10, 78⟩,
  ⟨307, 50, 8, 10, 86⟩,
  ⟨307, 256, 10, 10, 50⟩,
  ⟨307, 257, 8, 10, 76⟩,
  ⟨307, 258, 8, 10, 78⟩,
  ⟨307, 272, 8, 10, 78⟩,
  ⟨307, 274, 8, 10, 86⟩,
  ⟨307, 288, 8, 10, 76⟩,
  ⟨307, 289, 8, 10, 82⟩,
  ⟨307, 290, 8, 10, 84⟩,
  ⟨307, 304, 8, 10, 84⟩,
  ⟨307, 306, 8, 10, 76⟩,
  ⟨308, 4, 10, 8, 40⟩,
  ⟨308, 16, 10, 8, 40⟩,
  ⟨308, 20, 10, 10, 60⟩,
  ⟨308, 32, 10, 10, 40⟩,
  ⟨308, 36, 10, 10, 60⟩,
  ⟨308, 48, 10, 10, 60⟩,
  ⟨308, 52, 10, 10, 60⟩,
  ⟨308, 256, 10, 10, 40⟩,
  ⟨308, 260, 10, 10, 60⟩,
  ⟨308, 272, 10, 10, 60⟩,
  ⟨308, 276, 10, 10, 60⟩,
  ⟨308, 288, 8, 10, 56⟩,
  ⟨308, 292, 8, 10, 56⟩,
  ⟨308, 304, 8, 10, 56⟩,
  ⟨308, 308, 0, 10, 40⟩,
  ⟨309, 1, 10, 8, 50⟩,
  ⟨309, 4, 10, 6, 48⟩,
  ⟨309, 5, 10, 8, 80⟩,
  ⟨309, 16, 10, 8, 50⟩,
  ⟨309, 20, 10, 8, 80⟩,
  ⟨309, 32, 10, 10, 50⟩,
  ⟨309, 33, 8, 10, 80⟩,
  ⟨309, 36, 10, 10, 80⟩,
  ⟨309, 37, 8, 10, 90⟩,
  ⟨309, 48, 8, 10, 80⟩,
  ⟨309, 52, 8, 10, 90⟩,
  ⟨309, 256, 10, 10, 50⟩,
  ⟨309, 257, 8, 10, 80⟩,
  ⟨309, 260, 10, 10, 80⟩,
  ⟨309, 261, 8, 10, 90⟩,
  ⟨309, 272, 8, 10, 80⟩,
  ⟨309, 276, 8, 10, 90⟩,
  ⟨309, 288, 8, 10, 72⟩,
  ⟨309, 289, 6, 10, 80⟩,
  ⟨309, 292, 8, 10, 82⟩,
  ⟨309, 293, 8, 10, 74⟩,
  ⟨309, 304, 6, 10, 80⟩,
  ⟨309, 308, 8, 10, 74⟩]

theorem erdos1011PriceS10A5L5Range306Keys : erdos1011PriceS10A5L5Range306Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L5Range306Domain 306 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L5Range306Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 5) erdos1011PriceS10A5L5Limit erdos1011PriceS10A5L5Bad erdos1011PriceS10A5L5Range306Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L5Range306 {R J : Nat}
    (hR : 306 ≤ R ∧ R < 310) (hJ : J ∈ erdos1011CapUniverse 10 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L5Range306Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L5Range306Keys erdos1011PriceS10A5L5Range306Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L5Range306
