import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range215Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range215Table : List Erdos1011PriceWitness := [
  ⟨215, 1, 6, 4, 38⟩,
  ⟨215, 2, 4, 6, 36⟩,
  ⟨215, 4, 6, 4, 38⟩,
  ⟨215, 5, 4, 6, 58⟩,
  ⟨215, 16, 6, 2, 36⟩,
  ⟨215, 17, 4, 4, 58⟩,
  ⟨215, 18, 4, 6, 54⟩,
  ⟨215, 20, 4, 4, 60⟩,
  ⟨215, 21, 4, 6, 68⟩,
  ⟨215, 64, 6, 4, 38⟩,
  ⟨215, 65, 4, 6, 58⟩,
  ⟨215, 66, 4, 6, 54⟩,
  ⟨215, 68, 4, 6, 58⟩,
  ⟨215, 69, 4, 6, 66⟩,
  ⟨215, 80, 4, 4, 60⟩,
  ⟨215, 81, 4, 6, 68⟩,
  ⟨215, 82, 4, 6, 66⟩,
  ⟨215, 84, 4, 6, 70⟩,
  ⟨215, 85, 4, 6, 72⟩,
  ⟨215, 128, 6, 4, 38⟩,
  ⟨215, 129, 4, 6, 60⟩,
  ⟨215, 130, 4, 6, 54⟩,
  ⟨215, 132, 4, 6, 58⟩,
  ⟨215, 133, 4, 6, 70⟩,
  ⟨215, 144, 4, 4, 58⟩,
  ⟨215, 145, 4, 6, 70⟩,
  ⟨215, 146, 3, 6, 64⟩,
  ⟨215, 148, 4, 6, 68⟩,
  ⟨215, 149, 4, 6, 74⟩,
  ⟨216, 8, 6, 6, 28⟩,
  ⟨216, 16, 6, 6, 28⟩,
  ⟨216, 64, 6, 6, 28⟩,
  ⟨216, 72, 6, 6, 42⟩,
  ⟨216, 80, 6, 8, 44⟩,
  ⟨216, 128, 6, 6, 28⟩,
  ⟨216, 136, 6, 8, 40⟩,
  ⟨216, 144, 6, 6, 42⟩,
  ⟨217, 1, 6, 4, 32⟩,
  ⟨217, 8, 6, 6, 32⟩,
  ⟨217, 9, 4, 6, 50⟩,
  ⟨217, 16, 6, 6, 32⟩,
  ⟨217, 17, 6, 6, 50⟩,
  ⟨217, 64, 6, 6, 32⟩,
  ⟨217, 65, 6, 6, 50⟩,
  ⟨217, 72, 4, 6, 50⟩,
  ⟨217, 73, 4, 6, 54⟩,
  ⟨217, 80, 6, 6, 54⟩,
  ⟨217, 81, 4, 6, 62⟩,
  ⟨217, 128, 6, 6, 32⟩,
  ⟨217, 129, 6, 6, 52⟩,
  ⟨217, 136, 4, 6, 50⟩,
  ⟨217, 137, 4, 8, 56⟩,
  ⟨217, 144, 6, 6, 50⟩,
  ⟨217, 145, 4, 6, 60⟩,
  ⟨218, 2, 6, 4, 32⟩,
  ⟨218, 8, 6, 6, 32⟩,
  ⟨218, 10, 6, 6, 52⟩,
  ⟨218, 16, 6, 6, 32⟩,
  ⟨218, 18, 6, 6, 50⟩,
  ⟨218, 64, 6, 6, 32⟩,
  ⟨218, 66, 6, 6, 50⟩,
  ⟨218, 72, 6, 6, 50⟩,
  ⟨218, 74, 4, 6, 60⟩,
  ⟨218, 80, 6, 6, 54⟩,
  ⟨218, 82, 4, 6, 62⟩,
  ⟨218, 128, 6, 6, 32⟩,
  ⟨218, 130, 4, 6, 50⟩,
  ⟨218, 136, 4, 6, 50⟩,
  ⟨218, 138, 4, 8, 56⟩,
  ⟨218, 144, 4, 6, 50⟩,
  ⟨218, 146, 4, 6, 54⟩]

theorem erdos1011PriceS9A4L9Range215Keys : erdos1011PriceS9A4L9Range215Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range215Domain 215 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range215Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range215Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range215 {R J : Nat}
    (hR : 215 ≤ R ∧ R < 219) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range215Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range215Keys erdos1011PriceS9A4L9Range215Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range215
