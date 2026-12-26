import ProofLab.Erdos1011PriceS10A6L5StarBase

def erdos1011PriceS10A6L5StarRange321Domain : List Nat := (erdos1011CapUniverse 10 5 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L5StarRange321Table : List Erdos1011PriceWitness := [
  ⟨321, 1, 10, 10, 42⟩,
  ⟨321, 64, 10, 12, 38⟩,
  ⟨321, 65, 10, 12, 50⟩,
  ⟨321, 256, 10, 12, 38⟩,
  ⟨321, 257, 10, 12, 50⟩,
  ⟨321, 320, 8, 12, 44⟩,
  ⟨321, 321, 0, 12, 36⟩,
  ⟨322, 2, 10, 10, 42⟩,
  ⟨322, 64, 10, 12, 38⟩,
  ⟨322, 66, 10, 12, 50⟩,
  ⟨322, 256, 10, 12, 38⟩,
  ⟨322, 258, 10, 12, 50⟩,
  ⟨322, 320, 8, 12, 44⟩,
  ⟨322, 322, 0, 12, 36⟩,
  ⟨323, 1, 10, 10, 44⟩,
  ⟨323, 2, 10, 10, 44⟩,
  ⟨323, 64, 10, 10, 44⟩,
  ⟨323, 65, 10, 12, 66⟩,
  ⟨323, 66, 10, 12, 66⟩,
  ⟨323, 256, 10, 10, 44⟩,
  ⟨323, 257, 10, 12, 66⟩,
  ⟨323, 258, 10, 12, 66⟩,
  ⟨323, 320, 8, 12, 64⟩,
  ⟨323, 321, 8, 12, 64⟩,
  ⟨323, 322, 8, 12, 64⟩,
  ⟨324, 4, 10, 10, 42⟩,
  ⟨324, 64, 10, 12, 38⟩,
  ⟨324, 68, 10, 12, 50⟩,
  ⟨324, 256, 10, 12, 38⟩,
  ⟨324, 260, 10, 12, 50⟩,
  ⟨324, 320, 8, 12, 44⟩,
  ⟨324, 324, 0, 12, 36⟩,
  ⟨325, 1, 10, 8, 48⟩,
  ⟨325, 4, 10, 8, 48⟩,
  ⟨325, 5, 10, 10, 68⟩,
  ⟨325, 64, 10, 12, 46⟩,
  ⟨325, 65, 10, 12, 68⟩,
  ⟨325, 68, 10, 12, 68⟩,
  ⟨325, 69, 10, 12, 70⟩,
  ⟨325, 256, 10, 12, 46⟩,
  ⟨325, 257, 10, 12, 68⟩,
  ⟨325, 260, 10, 12, 68⟩,
  ⟨325, 261, 10, 12, 70⟩,
  ⟨325, 320, 8, 12, 60⟩,
  ⟨325, 321, 8, 12, 62⟩,
  ⟨325, 324, 8, 12, 62⟩,
  ⟨325, 325, 0, 12, 48⟩,
  ⟨326, 2, 10, 10, 44⟩,
  ⟨326, 4, 10, 10, 44⟩,
  ⟨326, 64, 10, 10, 44⟩,
  ⟨326, 66, 10, 12, 66⟩,
  ⟨326, 68, 10, 12, 66⟩,
  ⟨326, 256, 10, 10, 44⟩,
  ⟨326, 258, 10, 12, 66⟩,
  ⟨326, 260, 10, 12, 66⟩,
  ⟨326, 320, 8, 12, 64⟩,
  ⟨326, 322, 8, 12, 64⟩,
  ⟨326, 324, 8, 12, 64⟩,
  ⟨327, 1, 10, 8, 50⟩,
  ⟨327, 2, 10, 10, 50⟩,
  ⟨327, 4, 10, 8, 50⟩,
  ⟨327, 5, 8, 10, 80⟩,
  ⟨327, 64, 10, 10, 50⟩,
  ⟨327, 65, 8, 10, 80⟩,
  ⟨327, 66, 8, 10, 80⟩,
  ⟨327, 68, 8, 10, 80⟩,
  ⟨327, 69, 8, 10, 92⟩,
  ⟨327, 256, 10, 10, 50⟩,
  ⟨327, 257, 8, 10, 80⟩,
  ⟨327, 258, 8, 10, 80⟩,
  ⟨327, 260, 8, 10, 80⟩,
  ⟨327, 261, 8, 10, 92⟩,
  ⟨327, 320, 8, 10, 80⟩,
  ⟨327, 321, 8, 12, 90⟩,
  ⟨327, 322, 8, 12, 88⟩,
  ⟨327, 324, 8, 12, 90⟩,
  ⟨327, 325, 8, 12, 84⟩]

theorem erdos1011PriceS10A6L5StarRange321Keys : erdos1011PriceS10A6L5StarRange321Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L5StarRange321Domain 321 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L5StarRange321Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 6) erdos1011PriceS10A6L5StarLimit erdos1011PriceS10A6L5StarBad erdos1011PriceS10A6L5StarRange321Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L5StarRange321 {R J : Nat}
    (hR : 321 ≤ R ∧ R < 328) (hJ : J ∈ erdos1011CapUniverse 10 5 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L5StarLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L5StarBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L5StarRange321Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L5StarRange321Keys erdos1011PriceS10A6L5StarRange321Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L5StarRange321
