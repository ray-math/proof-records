import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange821Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange821Table : List Erdos1011PriceWitness := [
  ⟨821, 1, 8, 6, 54⟩,
  ⟨821, 4, 8, 4, 52⟩,
  ⟨821, 5, 8, 6, 86⟩,
  ⟨821, 16, 8, 6, 54⟩,
  ⟨821, 20, 8, 6, 86⟩,
  ⟨821, 32, 8, 8, 54⟩,
  ⟨821, 33, 8, 8, 88⟩,
  ⟨821, 36, 8, 8, 86⟩,
  ⟨821, 37, 8, 8, 106⟩,
  ⟨821, 48, 8, 8, 88⟩,
  ⟨821, 52, 8, 8, 106⟩,
  ⟨821, 256, 8, 8, 54⟩,
  ⟨821, 257, 8, 8, 88⟩,
  ⟨821, 260, 8, 8, 86⟩,
  ⟨821, 261, 8, 8, 106⟩,
  ⟨821, 272, 8, 8, 88⟩,
  ⟨821, 276, 8, 8, 106⟩,
  ⟨821, 288, 6, 10, 86⟩,
  ⟨821, 289, 6, 10, 102⟩,
  ⟨821, 292, 6, 10, 102⟩,
  ⟨821, 293, 6, 10, 108⟩,
  ⟨821, 304, 6, 10, 102⟩,
  ⟨821, 308, 6, 10, 108⟩,
  ⟨821, 512, 8, 8, 54⟩,
  ⟨821, 513, 8, 8, 88⟩,
  ⟨821, 516, 8, 8, 86⟩,
  ⟨821, 517, 8, 8, 106⟩,
  ⟨821, 528, 8, 8, 88⟩,
  ⟨821, 532, 8, 8, 106⟩,
  ⟨821, 544, 6, 10, 86⟩,
  ⟨821, 545, 6, 10, 102⟩,
  ⟨821, 548, 6, 10, 102⟩,
  ⟨821, 549, 6, 10, 108⟩,
  ⟨821, 560, 6, 10, 102⟩,
  ⟨821, 564, 6, 10, 108⟩,
  ⟨821, 768, 6, 10, 86⟩,
  ⟨821, 769, 6, 10, 102⟩,
  ⟨821, 772, 6, 10, 102⟩,
  ⟨821, 773, 6, 10, 108⟩,
  ⟨821, 784, 6, 10, 102⟩,
  ⟨821, 788, 6, 10, 108⟩,
  ⟨821, 800, 4, 12, 94⟩,
  ⟨821, 801, 4, 12, 92⟩,
  ⟨821, 804, 4, 12, 100⟩,
  ⟨821, 805, 4, 12, 90⟩,
  ⟨821, 816, 4, 12, 92⟩,
  ⟨821, 820, 4, 12, 90⟩]

theorem erdos1011PriceS10A6L5StarRange821Keys : erdos1011PriceS10A6L5StarRange821Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange821Domain 821 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange821Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange821Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange821 {R J : Nat}
    (hR : 821 ≤ R ∧ R < 822) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange821Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange821Keys erdos1011PriceS10A6L5StarRange821Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange821
