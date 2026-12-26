import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange526Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange526Table : List Erdos1011PriceWitness := [
  ⟨526, 2, 10, 10, 52⟩,
  ⟨526, 4, 10, 12, 50⟩,
  ⟨526, 8, 10, 10, 52⟩,
  ⟨526, 10, 10, 12, 72⟩,
  ⟨526, 512, 10, 12, 50⟩,
  ⟨526, 514, 10, 12, 70⟩,
  ⟨526, 516, 10, 12, 68⟩,
  ⟨526, 520, 10, 12, 70⟩,
  ⟨526, 522, 10, 12, 70⟩,
  ⟨527, 1, 10, 8, 56⟩,
  ⟨527, 2, 10, 10, 56⟩,
  ⟨527, 4, 10, 10, 56⟩,
  ⟨527, 5, 10, 10, 88⟩,
  ⟨527, 8, 10, 8, 56⟩,
  ⟨527, 9, 10, 10, 88⟩,
  ⟨527, 10, 10, 10, 88⟩,
  ⟨527, 512, 10, 10, 56⟩,
  ⟨527, 513, 10, 10, 88⟩,
  ⟨527, 514, 10, 12, 86⟩,
  ⟨527, 516, 10, 12, 86⟩,
  ⟨527, 517, 10, 12, 98⟩,
  ⟨527, 520, 10, 10, 88⟩,
  ⟨527, 521, 10, 12, 100⟩,
  ⟨527, 522, 10, 12, 98⟩,
  ⟨528, 16, 10, 12, 54⟩,
  ⟨528, 512, 10, 12, 26⟩,
  ⟨528, 528, 0, 12, 24⟩,
  ⟨529, 1, 10, 12, 50⟩,
  ⟨529, 16, 10, 12, 50⟩,
  ⟨529, 512, 10, 12, 40⟩,
  ⟨529, 513, 10, 12, 48⟩,
  ⟨529, 528, 10, 12, 48⟩,
  ⟨530, 2, 10, 10, 56⟩,
  ⟨530, 16, 10, 10, 56⟩,
  ⟨530, 18, 10, 12, 66⟩,
  ⟨530, 512, 10, 12, 36⟩,
  ⟨530, 514, 10, 12, 46⟩,
  ⟨530, 528, 10, 12, 46⟩,
  ⟨530, 530, 0, 12, 36⟩,
  ⟨531, 1, 10, 12, 50⟩,
  ⟨531, 2, 10, 10, 52⟩,
  ⟨531, 16, 10, 10, 52⟩,
  ⟨531, 18, 10, 12, 72⟩,
  ⟨531, 512, 10, 12, 50⟩,
  ⟨531, 513, 10, 12, 68⟩,
  ⟨531, 514, 10, 12, 70⟩,
  ⟨531, 528, 10, 12, 70⟩,
  ⟨531, 530, 10, 12, 70⟩,
  ⟨532, 4, 10, 10, 56⟩,
  ⟨532, 16, 10, 10, 56⟩,
  ⟨532, 20, 10, 12, 66⟩,
  ⟨532, 512, 10, 12, 36⟩,
  ⟨532, 516, 10, 12, 46⟩,
  ⟨532, 528, 10, 12, 46⟩,
  ⟨532, 532, 0, 12, 36⟩,
  ⟨533, 1, 10, 10, 56⟩,
  ⟨533, 4, 10, 8, 56⟩,
  ⟨533, 5, 10, 10, 78⟩,
  ⟨533, 16, 10, 10, 56⟩,
  ⟨533, 20, 10, 10, 78⟩,
  ⟨533, 512, 10, 12, 46⟩,
  ⟨533, 513, 10, 12, 66⟩,
  ⟨533, 516, 10, 12, 68⟩,
  ⟨533, 517, 10, 12, 68⟩,
  ⟨533, 528, 10, 12, 66⟩,
  ⟨533, 532, 10, 12, 68⟩,
  ⟨534, 2, 10, 10, 56⟩,
  ⟨534, 4, 10, 10, 56⟩,
  ⟨534, 16, 10, 8, 56⟩,
  ⟨534, 18, 10, 10, 78⟩,
  ⟨534, 20, 10, 10, 78⟩,
  ⟨534, 512, 10, 12, 46⟩,
  ⟨534, 514, 10, 12, 66⟩,
  ⟨534, 516, 10, 12, 66⟩,
  ⟨534, 528, 10, 12, 68⟩,
  ⟨534, 530, 10, 12, 68⟩,
  ⟨534, 532, 10, 12, 68⟩]

theorem erdos1011PriceS10A6L5StarRange526Keys : erdos1011PriceS10A6L5StarRange526Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange526Domain 526 9 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange526Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange526Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange526 {R J : Nat}
    (hR : 526 ≤ R ∧ R < 535) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange526Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange526Keys erdos1011PriceS10A6L5StarRange526Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange526
