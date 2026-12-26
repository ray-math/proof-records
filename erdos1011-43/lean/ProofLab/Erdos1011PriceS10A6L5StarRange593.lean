import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange593Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange593Table : List Erdos1011PriceWitness := [
  ⟨593, 1, 10, 10, 44⟩,
  ⟨593, 16, 10, 10, 44⟩,
  ⟨593, 64, 10, 10, 44⟩,
  ⟨593, 65, 10, 12, 66⟩,
  ⟨593, 80, 10, 12, 66⟩,
  ⟨593, 512, 10, 10, 44⟩,
  ⟨593, 513, 10, 12, 66⟩,
  ⟨593, 528, 10, 12, 66⟩,
  ⟨593, 576, 8, 12, 64⟩,
  ⟨593, 577, 8, 12, 64⟩,
  ⟨593, 592, 8, 12, 64⟩,
  ⟨594, 2, 10, 8, 48⟩,
  ⟨594, 16, 10, 8, 48⟩,
  ⟨594, 18, 10, 10, 68⟩,
  ⟨594, 64, 10, 12, 46⟩,
  ⟨594, 66, 10, 12, 68⟩,
  ⟨594, 80, 10, 12, 68⟩,
  ⟨594, 82, 10, 12, 70⟩,
  ⟨594, 512, 10, 12, 46⟩,
  ⟨594, 514, 10, 12, 68⟩,
  ⟨594, 528, 10, 12, 68⟩,
  ⟨594, 530, 10, 12, 70⟩,
  ⟨594, 576, 8, 12, 60⟩,
  ⟨594, 578, 8, 12, 62⟩,
  ⟨594, 592, 8, 12, 62⟩,
  ⟨594, 594, 0, 12, 48⟩,
  ⟨595, 1, 10, 10, 50⟩,
  ⟨595, 2, 10, 8, 50⟩,
  ⟨595, 16, 10, 8, 50⟩,
  ⟨595, 18, 8, 10, 80⟩,
  ⟨595, 64, 10, 10, 50⟩,
  ⟨595, 65, 8, 10, 80⟩,
  ⟨595, 66, 8, 10, 80⟩,
  ⟨595, 80, 8, 10, 80⟩,
  ⟨595, 82, 8, 10, 92⟩,
  ⟨595, 512, 10, 10, 50⟩,
  ⟨595, 513, 8, 10, 80⟩,
  ⟨595, 514, 8, 10, 80⟩,
  ⟨595, 528, 8, 10, 80⟩,
  ⟨595, 530, 8, 10, 92⟩,
  ⟨595, 576, 8, 10, 80⟩,
  ⟨595, 577, 8, 12, 88⟩,
  ⟨595, 578, 8, 12, 90⟩,
  ⟨595, 592, 8, 12, 90⟩,
  ⟨595, 594, 8, 12, 84⟩,
  ⟨596, 4, 10, 8, 48⟩,
  ⟨596, 16, 10, 8, 48⟩,
  ⟨596, 20, 10, 10, 68⟩,
  ⟨596, 64, 10, 12, 46⟩,
  ⟨596, 68, 10, 12, 68⟩,
  ⟨596, 80, 10, 12, 68⟩,
  ⟨596, 84, 10, 12, 70⟩,
  ⟨596, 512, 10, 12, 46⟩,
  ⟨596, 516, 10, 12, 68⟩,
  ⟨596, 528, 10, 12, 68⟩,
  ⟨596, 532, 10, 12, 70⟩,
  ⟨596, 576, 8, 12, 60⟩,
  ⟨596, 580, 8, 12, 62⟩,
  ⟨596, 592, 8, 12, 62⟩,
  ⟨596, 596, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange593Keys : erdos1011PriceS10A6L5StarRange593Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange593Domain 593 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange593Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange593Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange593 {R J : Nat}
    (hR : 593 ≤ R ∧ R < 597) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange593Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange593Keys erdos1011PriceS10A6L5StarRange593Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange593
