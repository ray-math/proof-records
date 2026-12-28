import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange321Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange321Table : List Erdos1011PriceWitness := [
  ⟨321, 1, 10, 10, 42⟩,
  ⟨321, 64, 10, 12, 38⟩,
  ⟨321, 65, 10, 12, 50⟩,
  ⟨321, 256, 10, 12, 38⟩,
  ⟨321, 257, 10, 12, 50⟩,
  ⟨321, 320, 8, 14, 48⟩,
  ⟨321, 321, 0, 14, 42⟩,
  ⟨322, 2, 10, 10, 42⟩,
  ⟨322, 64, 10, 12, 38⟩,
  ⟨322, 66, 10, 12, 50⟩,
  ⟨322, 256, 10, 12, 38⟩,
  ⟨322, 258, 10, 12, 50⟩,
  ⟨322, 320, 8, 14, 48⟩,
  ⟨322, 322, 0, 14, 42⟩,
  ⟨323, 1, 10, 10, 44⟩,
  ⟨323, 2, 10, 10, 44⟩,
  ⟨323, 64, 10, 10, 44⟩,
  ⟨323, 65, 10, 12, 66⟩,
  ⟨323, 66, 10, 12, 66⟩,
  ⟨323, 256, 10, 10, 44⟩,
  ⟨323, 257, 10, 12, 66⟩,
  ⟨323, 258, 10, 12, 66⟩,
  ⟨323, 320, 8, 12, 66⟩,
  ⟨323, 321, 8, 12, 70⟩,
  ⟨323, 322, 8, 12, 70⟩,
  ⟨324, 4, 10, 10, 42⟩,
  ⟨324, 64, 10, 12, 38⟩,
  ⟨324, 68, 10, 12, 50⟩,
  ⟨324, 256, 10, 12, 38⟩,
  ⟨324, 260, 10, 12, 50⟩,
  ⟨324, 320, 8, 14, 48⟩,
  ⟨324, 324, 0, 14, 42⟩,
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
  ⟨325, 320, 8, 12, 64⟩,
  ⟨325, 321, 8, 12, 68⟩,
  ⟨325, 324, 8, 12, 68⟩,
  ⟨325, 325, 0, 14, 56⟩,
  ⟨326, 2, 10, 10, 44⟩,
  ⟨326, 4, 10, 10, 44⟩,
  ⟨326, 64, 10, 10, 44⟩,
  ⟨326, 66, 10, 12, 66⟩,
  ⟨326, 68, 10, 12, 66⟩,
  ⟨326, 256, 10, 10, 44⟩,
  ⟨326, 258, 10, 12, 66⟩,
  ⟨326, 260, 10, 12, 66⟩,
  ⟨326, 320, 8, 12, 66⟩,
  ⟨326, 322, 8, 12, 70⟩,
  ⟨326, 324, 8, 12, 70⟩,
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
  ⟨327, 321, 8, 12, 92⟩,
  ⟨327, 322, 8, 12, 92⟩,
  ⟨327, 324, 8, 12, 92⟩,
  ⟨327, 325, 8, 12, 90⟩]

theorem erdos1011PriceS10A7L5EdgeRange321Keys : erdos1011PriceS10A7L5EdgeRange321Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange321Domain 321 7 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange321Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange321Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange321 {R J : Nat}
    (hR : 321 ≤ R ∧ R < 328) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange321Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange321Keys erdos1011PriceS10A7L5EdgeRange321Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange321
