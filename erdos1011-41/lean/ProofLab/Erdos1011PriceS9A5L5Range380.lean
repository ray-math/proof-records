import ProofLab.Erdos1011PriceS9A5L5Base

def erdos1011PriceS9A5L5Range380Domain : List Nat := (erdos1011CapUniverse 9 5 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L5Range380Table : List Erdos1011PriceWitness := [
  ⟨380, 4, 6, 4, 36⟩,
  ⟨380, 8, 6, 6, 36⟩,
  ⟨380, 16, 6, 4, 36⟩,
  ⟨380, 20, 4, 6, 60⟩,
  ⟨380, 32, 6, 6, 36⟩,
  ⟨380, 36, 4, 6, 60⟩,
  ⟨380, 40, 4, 6, 60⟩,
  ⟨380, 48, 4, 6, 60⟩,
  ⟨380, 52, 4, 6, 72⟩,
  ⟨380, 64, 6, 6, 36⟩,
  ⟨380, 68, 4, 6, 60⟩,
  ⟨380, 72, 4, 6, 60⟩,
  ⟨380, 80, 4, 6, 60⟩,
  ⟨380, 84, 4, 6, 72⟩,
  ⟨380, 96, 4, 6, 60⟩,
  ⟨380, 100, 4, 8, 72⟩,
  ⟨380, 104, 4, 8, 72⟩,
  ⟨380, 112, 4, 8, 72⟩,
  ⟨380, 116, 4, 8, 78⟩,
  ⟨380, 256, 6, 6, 36⟩,
  ⟨380, 260, 4, 6, 60⟩,
  ⟨380, 264, 4, 6, 60⟩,
  ⟨380, 272, 4, 6, 60⟩,
  ⟨380, 276, 4, 6, 72⟩,
  ⟨380, 288, 4, 6, 60⟩,
  ⟨380, 292, 4, 8, 72⟩,
  ⟨380, 296, 4, 8, 72⟩,
  ⟨380, 304, 4, 8, 72⟩,
  ⟨380, 308, 4, 8, 78⟩,
  ⟨380, 320, 4, 6, 60⟩,
  ⟨380, 324, 4, 8, 72⟩,
  ⟨380, 328, 4, 8, 72⟩,
  ⟨380, 336, 4, 8, 72⟩,
  ⟨380, 340, 4, 8, 78⟩,
  ⟨380, 352, 4, 8, 72⟩,
  ⟨380, 356, 2, 10, 78⟩,
  ⟨380, 360, 2, 10, 74⟩,
  ⟨380, 368, 2, 10, 78⟩,
  ⟨380, 372, 2, 10, 74⟩]

theorem erdos1011PriceS9A5L5Range380Keys : erdos1011PriceS9A5L5Range380Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L5Range380Domain 380 1 := by decide +kernel

theorem erdos1011PriceS9A5L5Range380Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 5) erdos1011PriceS9A5L5Limit erdos1011PriceS9A5L5Bad erdos1011PriceS9A5L5Range380Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L5Range380 {R J : Nat}
    (hR : 380 ≤ R ∧ R < 381) (hJ : J ∈ erdos1011CapUniverse 9 5 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L5Range380Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L5Range380Keys erdos1011PriceS9A5L5Range380Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L5Range380
