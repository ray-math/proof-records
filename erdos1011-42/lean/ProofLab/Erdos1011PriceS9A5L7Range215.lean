import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range215Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 6, 6, 42⟩,
  ⟨215, 2, 6, 6, 42⟩,
  ⟨215, 4, 6, 4, 42⟩,
  ⟨215, 5, 6, 6, 68⟩,
  ⟨215, 16, 6, 2, 40⟩,
  ⟨215, 17, 6, 6, 66⟩,
  ⟨215, 18, 6, 6, 66⟩,
  ⟨215, 20, 6, 4, 66⟩,
  ⟨215, 21, 5, 6, 82⟩,
  ⟨215, 64, 6, 4, 42⟩,
  ⟨215, 66, 6, 6, 68⟩,
  ⟨215, 68, 6, 6, 66⟩,
  ⟨215, 80, 6, 4, 66⟩,
  ⟨215, 82, 5, 6, 82⟩,
  ⟨215, 84, 6, 6, 80⟩,
  ⟨215, 128, 6, 6, 42⟩,
  ⟨215, 129, 4, 8, 64⟩,
  ⟨215, 130, 4, 8, 64⟩,
  ⟨215, 132, 6, 6, 68⟩,
  ⟨215, 133, 4, 8, 76⟩,
  ⟨215, 144, 6, 6, 66⟩,
  ⟨215, 145, 4, 8, 76⟩,
  ⟨215, 146, 4, 8, 76⟩,
  ⟨215, 148, 4, 6, 82⟩,
  ⟨215, 149, 4, 8, 82⟩,
  ⟨215, 192, 6, 6, 68⟩,
  ⟨215, 194, 4, 8, 76⟩,
  ⟨215, 196, 4, 8, 80⟩,
  ⟨215, 208, 4, 6, 82⟩,
  ⟨215, 210, 4, 8, 82⟩,
  ⟨215, 212, 4, 8, 86⟩,
  ⟨216, 8, 8, 8, 34⟩,
  ⟨216, 16, 8, 6, 34⟩,
  ⟨216, 64, 8, 6, 32⟩,
  ⟨216, 72, 8, 8, 50⟩,
  ⟨216, 80, 8, 8, 50⟩,
  ⟨216, 128, 6, 8, 34⟩,
  ⟨216, 136, 6, 10, 46⟩,
  ⟨216, 144, 6, 8, 48⟩,
  ⟨216, 192, 6, 8, 48⟩,
  ⟨216, 200, 6, 10, 50⟩,
  ⟨216, 208, 6, 10, 52⟩,
  ⟨217, 1, 6, 6, 38⟩,
  ⟨217, 8, 6, 6, 38⟩,
  ⟨217, 9, 6, 8, 56⟩,
  ⟨217, 16, 6, 6, 38⟩,
  ⟨217, 17, 6, 6, 58⟩,
  ⟨217, 64, 6, 6, 38⟩,
  ⟨217, 72, 6, 6, 58⟩,
  ⟨217, 80, 6, 6, 60⟩,
  ⟨217, 128, 6, 8, 36⟩,
  ⟨217, 129, 6, 8, 56⟩,
  ⟨217, 136, 6, 8, 56⟩,
  ⟨217, 137, 4, 8, 62⟩,
  ⟨217, 144, 6, 8, 56⟩,
  ⟨217, 145, 4, 8, 66⟩,
  ⟨217, 192, 6, 8, 56⟩,
  ⟨217, 200, 4, 8, 66⟩,
  ⟨217, 208, 6, 8, 68⟩]

theorem erdos1011PriceS9A5L7Range215Keys : erdos1011PriceS9A5L7Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range215Domain 215 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range215Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 218) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range215Keys erdos1011PriceS9A5L7Range215Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range215
