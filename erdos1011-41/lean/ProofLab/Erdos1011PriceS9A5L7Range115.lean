import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range115Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 8, 8, 40⟩,
  ⟨115, 2, 8, 6, 40⟩,
  ⟨115, 16, 8, 6, 40⟩,
  ⟨115, 17, 6, 8, 64⟩,
  ⟨115, 18, 6, 8, 64⟩,
  ⟨115, 32, 8, 8, 40⟩,
  ⟨115, 33, 6, 8, 64⟩,
  ⟨115, 34, 6, 8, 64⟩,
  ⟨115, 64, 8, 8, 40⟩,
  ⟨115, 66, 6, 8, 64⟩,
  ⟨115, 80, 6, 8, 64⟩,
  ⟨115, 82, 6, 8, 74⟩,
  ⟨116, 4, 8, 6, 38⟩,
  ⟨116, 16, 8, 8, 38⟩,
  ⟨116, 20, 8, 8, 56⟩,
  ⟨116, 32, 8, 10, 36⟩,
  ⟨116, 36, 8, 10, 54⟩,
  ⟨116, 64, 8, 8, 38⟩,
  ⟨116, 68, 8, 8, 54⟩,
  ⟨116, 80, 8, 8, 56⟩,
  ⟨116, 84, 8, 10, 58⟩,
  ⟨117, 1, 8, 6, 44⟩,
  ⟨117, 4, 8, 4, 42⟩,
  ⟨117, 5, 8, 6, 68⟩,
  ⟨117, 16, 8, 6, 44⟩,
  ⟨117, 17, 8, 8, 68⟩,
  ⟨117, 20, 8, 6, 68⟩,
  ⟨117, 21, 8, 8, 78⟩,
  ⟨117, 32, 8, 8, 44⟩,
  ⟨117, 33, 6, 8, 70⟩,
  ⟨117, 36, 8, 8, 68⟩,
  ⟨117, 37, 6, 8, 80⟩,
  ⟨117, 64, 8, 8, 44⟩,
  ⟨117, 68, 8, 8, 68⟩,
  ⟨117, 80, 6, 8, 70⟩,
  ⟨117, 84, 6, 8, 80⟩,
  ⟨118, 2, 8, 6, 42⟩,
  ⟨118, 4, 8, 6, 42⟩,
  ⟨118, 16, 8, 6, 42⟩,
  ⟨118, 18, 8, 8, 66⟩,
  ⟨118, 20, 8, 8, 68⟩,
  ⟨118, 32, 6, 8, 42⟩,
  ⟨118, 34, 6, 8, 62⟩,
  ⟨118, 36, 6, 8, 62⟩,
  ⟨118, 64, 8, 6, 42⟩,
  ⟨118, 66, 8, 8, 68⟩,
  ⟨118, 68, 8, 8, 66⟩,
  ⟨118, 80, 8, 8, 66⟩,
  ⟨118, 82, 6, 8, 78⟩,
  ⟨118, 84, 6, 8, 78⟩,
  ⟨119, 1, 6, 6, 44⟩,
  ⟨119, 2, 6, 6, 44⟩,
  ⟨119, 4, 6, 4, 44⟩,
  ⟨119, 5, 6, 6, 70⟩,
  ⟨119, 16, 6, 4, 44⟩,
  ⟨119, 17, 6, 6, 70⟩,
  ⟨119, 18, 6, 6, 70⟩,
  ⟨119, 20, 6, 6, 70⟩,
  ⟨119, 21, 6, 8, 86⟩,
  ⟨119, 32, 6, 6, 44⟩,
  ⟨119, 33, 6, 8, 70⟩,
  ⟨119, 34, 6, 8, 70⟩,
  ⟨119, 36, 6, 6, 70⟩,
  ⟨119, 37, 5, 8, 86⟩,
  ⟨119, 64, 6, 6, 44⟩,
  ⟨119, 66, 6, 8, 70⟩,
  ⟨119, 68, 6, 6, 70⟩,
  ⟨119, 80, 6, 6, 70⟩,
  ⟨119, 82, 5, 8, 86⟩,
  ⟨119, 84, 6, 8, 86⟩,
  ⟨120, 8, 8, 8, 36⟩,
  ⟨120, 16, 8, 8, 36⟩,
  ⟨120, 32, 8, 8, 36⟩,
  ⟨120, 40, 8, 10, 54⟩,
  ⟨120, 64, 8, 8, 36⟩,
  ⟨120, 72, 8, 8, 54⟩,
  ⟨120, 80, 8, 10, 54⟩]

theorem erdos1011PriceS9A5L7Range115Keys : erdos1011PriceS9A5L7Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range115Domain 115 6 := by decide +kernel

theorem erdos1011PriceS9A5L7Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 121) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range115Keys erdos1011PriceS9A5L7Range115Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range115
