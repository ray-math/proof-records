import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange698Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange698Table : List Erdos1011PriceWitness := [
  ⟨698, 2, 8, 4, 52⟩,
  ⟨698, 8, 8, 6, 54⟩,
  ⟨698, 10, 8, 6, 86⟩,
  ⟨698, 16, 8, 6, 54⟩,
  ⟨698, 18, 8, 6, 86⟩,
  ⟨698, 32, 8, 8, 54⟩,
  ⟨698, 34, 8, 8, 86⟩,
  ⟨698, 40, 8, 8, 88⟩,
  ⟨698, 42, 8, 8, 106⟩,
  ⟨698, 48, 8, 8, 88⟩,
  ⟨698, 50, 8, 8, 106⟩,
  ⟨698, 128, 8, 8, 54⟩,
  ⟨698, 130, 8, 8, 86⟩,
  ⟨698, 136, 8, 8, 88⟩,
  ⟨698, 138, 8, 8, 106⟩,
  ⟨698, 144, 8, 8, 88⟩,
  ⟨698, 146, 8, 8, 106⟩,
  ⟨698, 160, 6, 10, 86⟩,
  ⟨698, 162, 6, 10, 102⟩,
  ⟨698, 168, 6, 10, 102⟩,
  ⟨698, 170, 6, 10, 108⟩,
  ⟨698, 176, 6, 10, 102⟩,
  ⟨698, 178, 6, 10, 108⟩,
  ⟨698, 512, 8, 8, 54⟩,
  ⟨698, 514, 8, 8, 86⟩,
  ⟨698, 520, 8, 8, 88⟩,
  ⟨698, 522, 8, 8, 106⟩,
  ⟨698, 528, 8, 8, 88⟩,
  ⟨698, 530, 8, 8, 106⟩,
  ⟨698, 544, 6, 10, 86⟩,
  ⟨698, 546, 6, 10, 102⟩,
  ⟨698, 552, 6, 10, 102⟩,
  ⟨698, 554, 6, 10, 108⟩,
  ⟨698, 560, 6, 10, 102⟩,
  ⟨698, 562, 6, 10, 108⟩,
  ⟨698, 640, 6, 10, 86⟩,
  ⟨698, 642, 6, 10, 102⟩,
  ⟨698, 648, 6, 10, 102⟩,
  ⟨698, 650, 6, 10, 108⟩,
  ⟨698, 656, 6, 10, 102⟩,
  ⟨698, 658, 6, 10, 108⟩,
  ⟨698, 672, 4, 12, 94⟩,
  ⟨698, 674, 4, 12, 100⟩,
  ⟨698, 680, 4, 12, 92⟩,
  ⟨698, 682, 4, 12, 90⟩,
  ⟨698, 688, 4, 12, 92⟩,
  ⟨698, 690, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange698Keys : erdos1011PriceS10A6L5StarRange698Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange698Domain 698 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange698Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange698Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange698 {R J : Nat}
    (hR : 698 ≤ R ∧ R < 699) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange698Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange698Keys erdos1011PriceS10A6L5StarRange698Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange698
