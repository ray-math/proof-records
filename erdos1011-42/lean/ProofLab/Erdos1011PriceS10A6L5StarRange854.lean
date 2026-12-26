import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange854Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange854Table : List Erdos1011PriceWitness := [
  ⟨854, 2, 8, 6, 54⟩,
  ⟨854, 4, 8, 6, 54⟩,
  ⟨854, 16, 8, 4, 52⟩,
  ⟨854, 18, 8, 6, 86⟩,
  ⟨854, 20, 8, 6, 86⟩,
  ⟨854, 64, 8, 8, 54⟩,
  ⟨854, 66, 8, 8, 88⟩,
  ⟨854, 68, 8, 8, 88⟩,
  ⟨854, 80, 8, 8, 86⟩,
  ⟨854, 82, 8, 8, 106⟩,
  ⟨854, 84, 8, 8, 106⟩,
  ⟨854, 256, 8, 8, 54⟩,
  ⟨854, 258, 8, 8, 88⟩,
  ⟨854, 260, 8, 8, 88⟩,
  ⟨854, 272, 8, 8, 86⟩,
  ⟨854, 274, 8, 8, 106⟩,
  ⟨854, 276, 8, 8, 106⟩,
  ⟨854, 320, 6, 10, 86⟩,
  ⟨854, 322, 6, 10, 102⟩,
  ⟨854, 324, 6, 10, 102⟩,
  ⟨854, 336, 6, 10, 102⟩,
  ⟨854, 338, 6, 10, 108⟩,
  ⟨854, 340, 6, 10, 108⟩,
  ⟨854, 512, 8, 8, 54⟩,
  ⟨854, 514, 8, 8, 88⟩,
  ⟨854, 516, 8, 8, 88⟩,
  ⟨854, 528, 8, 8, 86⟩,
  ⟨854, 530, 8, 8, 106⟩,
  ⟨854, 532, 8, 8, 106⟩,
  ⟨854, 576, 6, 10, 86⟩,
  ⟨854, 578, 6, 10, 102⟩,
  ⟨854, 580, 6, 10, 102⟩,
  ⟨854, 592, 6, 10, 102⟩,
  ⟨854, 594, 6, 10, 108⟩,
  ⟨854, 596, 6, 10, 108⟩,
  ⟨854, 768, 6, 10, 86⟩,
  ⟨854, 770, 6, 10, 102⟩,
  ⟨854, 772, 6, 10, 102⟩,
  ⟨854, 784, 6, 10, 102⟩,
  ⟨854, 786, 6, 10, 108⟩,
  ⟨854, 788, 6, 10, 108⟩,
  ⟨854, 832, 4, 12, 94⟩,
  ⟨854, 834, 4, 12, 92⟩,
  ⟨854, 836, 4, 12, 92⟩,
  ⟨854, 848, 4, 12, 100⟩,
  ⟨854, 850, 4, 12, 90⟩,
  ⟨854, 852, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange854Keys : erdos1011PriceS10A6L5StarRange854Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange854Domain 854 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange854Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange854Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange854 {R J : Nat}
    (hR : 854 ≤ R ∧ R < 855) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange854Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange854Keys erdos1011PriceS10A6L5StarRange854Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange854
