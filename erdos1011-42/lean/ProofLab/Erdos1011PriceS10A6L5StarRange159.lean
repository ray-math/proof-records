import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange159Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 8, 8, 60⟩,
  ⟨159, 2, 8, 8, 60⟩,
  ⟨159, 4, 8, 8, 60⟩,
  ⟨159, 5, 8, 10, 94⟩,
  ⟨159, 8, 8, 8, 60⟩,
  ⟨159, 9, 8, 10, 94⟩,
  ⟨159, 10, 8, 10, 94⟩,
  ⟨159, 16, 8, 8, 60⟩,
  ⟨159, 18, 8, 10, 94⟩,
  ⟨159, 20, 8, 10, 94⟩,
  ⟨159, 128, 8, 8, 60⟩,
  ⟨159, 129, 8, 10, 94⟩,
  ⟨159, 130, 8, 10, 94⟩,
  ⟨159, 132, 8, 10, 94⟩,
  ⟨159, 133, 8, 12, 114⟩,
  ⟨159, 136, 8, 10, 94⟩,
  ⟨159, 137, 8, 12, 114⟩,
  ⟨159, 138, 8, 12, 114⟩,
  ⟨159, 144, 8, 10, 94⟩,
  ⟨159, 146, 8, 12, 114⟩,
  ⟨159, 148, 8, 12, 114⟩,
  ⟨160, 32, 10, 12, 32⟩,
  ⟨160, 128, 10, 12, 32⟩,
  ⟨160, 160, 0, 12, 24⟩,
  ⟨161, 1, 10, 10, 42⟩,
  ⟨161, 32, 10, 12, 38⟩,
  ⟨161, 33, 10, 12, 50⟩,
  ⟨161, 128, 10, 12, 38⟩,
  ⟨161, 129, 10, 12, 50⟩,
  ⟨161, 160, 8, 12, 44⟩,
  ⟨161, 161, 0, 12, 36⟩,
  ⟨162, 2, 10, 10, 42⟩,
  ⟨162, 32, 10, 12, 38⟩,
  ⟨162, 34, 10, 12, 50⟩,
  ⟨162, 128, 10, 12, 38⟩,
  ⟨162, 130, 10, 12, 50⟩,
  ⟨162, 160, 8, 12, 44⟩,
  ⟨162, 162, 0, 12, 36⟩,
  ⟨163, 1, 10, 10, 44⟩,
  ⟨163, 2, 10, 10, 44⟩,
  ⟨163, 32, 10, 10, 44⟩,
  ⟨163, 33, 10, 12, 66⟩,
  ⟨163, 34, 10, 12, 66⟩,
  ⟨163, 128, 10, 10, 44⟩,
  ⟨163, 129, 10, 12, 66⟩,
  ⟨163, 130, 10, 12, 66⟩,
  ⟨163, 160, 8, 12, 64⟩,
  ⟨163, 161, 8, 12, 64⟩,
  ⟨163, 162, 8, 12, 64⟩,
  ⟨164, 4, 10, 10, 42⟩,
  ⟨164, 32, 10, 12, 38⟩,
  ⟨164, 36, 10, 12, 50⟩,
  ⟨164, 128, 10, 12, 38⟩,
  ⟨164, 132, 10, 12, 50⟩,
  ⟨164, 160, 8, 12, 44⟩,
  ⟨164, 164, 0, 12, 36⟩,
  ⟨165, 1, 10, 8, 48⟩,
  ⟨165, 4, 10, 8, 48⟩,
  ⟨165, 5, 10, 10, 68⟩,
  ⟨165, 32, 10, 12, 46⟩,
  ⟨165, 33, 10, 12, 68⟩,
  ⟨165, 36, 10, 12, 68⟩,
  ⟨165, 37, 10, 12, 70⟩,
  ⟨165, 128, 10, 12, 46⟩,
  ⟨165, 129, 10, 12, 68⟩,
  ⟨165, 132, 10, 12, 68⟩,
  ⟨165, 133, 10, 12, 70⟩,
  ⟨165, 160, 8, 12, 60⟩,
  ⟨165, 161, 8, 12, 62⟩,
  ⟨165, 164, 8, 12, 62⟩,
  ⟨165, 165, 0, 12, 48⟩]

theorem erdos1011PriceS10A6L5StarRange159Keys : erdos1011PriceS10A6L5StarRange159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange159Domain 159 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange159Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange159Keys erdos1011PriceS10A6L5StarRange159Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange159
