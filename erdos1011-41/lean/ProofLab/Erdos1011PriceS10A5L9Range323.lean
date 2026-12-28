import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range323Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range323Table : List Erdos1011PriceWitness := [
  ⟨323, 1, 8, 10, 36⟩,
  ⟨323, 2, 8, 8, 40⟩,
  ⟨323, 64, 10, 6, 38⟩,
  ⟨323, 65, 8, 10, 54⟩,
  ⟨323, 66, 8, 8, 56⟩,
  ⟨323, 256, 10, 8, 38⟩,
  ⟨323, 258, 8, 8, 58⟩,
  ⟨323, 320, 8, 8, 58⟩,
  ⟨323, 322, 8, 10, 60⟩,
  ⟨324, 4, 8, 10, 28⟩,
  ⟨324, 64, 10, 8, 28⟩,
  ⟨324, 68, 8, 10, 38⟩,
  ⟨324, 256, 8, 8, 30⟩,
  ⟨324, 260, 8, 10, 36⟩,
  ⟨324, 320, 8, 10, 40⟩,
  ⟨324, 324, 0, 10, 30⟩,
  ⟨325, 1, 8, 8, 36⟩,
  ⟨325, 4, 8, 8, 36⟩,
  ⟨325, 5, 8, 10, 54⟩,
  ⟨325, 64, 8, 8, 36⟩,
  ⟨325, 65, 8, 8, 52⟩,
  ⟨325, 68, 8, 8, 52⟩,
  ⟨325, 69, 8, 10, 56⟩,
  ⟨325, 256, 8, 8, 36⟩,
  ⟨325, 260, 8, 8, 52⟩,
  ⟨325, 320, 8, 10, 54⟩,
  ⟨325, 324, 8, 10, 56⟩,
  ⟨326, 2, 8, 8, 38⟩,
  ⟨326, 4, 8, 10, 36⟩,
  ⟨326, 64, 8, 8, 38⟩,
  ⟨326, 66, 8, 8, 54⟩,
  ⟨326, 68, 8, 10, 54⟩,
  ⟨326, 256, 8, 6, 38⟩,
  ⟨326, 258, 8, 8, 56⟩,
  ⟨326, 260, 8, 8, 54⟩,
  ⟨326, 320, 8, 8, 54⟩,
  ⟨326, 322, 8, 10, 58⟩,
  ⟨326, 324, 8, 10, 56⟩,
  ⟨327, 1, 8, 8, 44⟩,
  ⟨327, 2, 8, 8, 44⟩,
  ⟨327, 4, 8, 8, 44⟩,
  ⟨327, 5, 8, 10, 70⟩,
  ⟨327, 64, 8, 6, 42⟩,
  ⟨327, 65, 8, 8, 68⟩,
  ⟨327, 66, 8, 8, 68⟩,
  ⟨327, 68, 8, 8, 68⟩,
  ⟨327, 69, 8, 10, 80⟩,
  ⟨327, 256, 8, 6, 44⟩,
  ⟨327, 258, 8, 8, 70⟩,
  ⟨327, 260, 8, 8, 68⟩,
  ⟨327, 320, 8, 8, 68⟩,
  ⟨327, 322, 8, 10, 80⟩,
  ⟨327, 324, 8, 8, 78⟩,
  ⟨328, 8, 8, 10, 28⟩,
  ⟨328, 64, 8, 8, 30⟩,
  ⟨328, 72, 8, 10, 36⟩,
  ⟨328, 256, 10, 8, 28⟩,
  ⟨328, 264, 8, 10, 38⟩,
  ⟨328, 320, 8, 10, 40⟩,
  ⟨328, 328, 0, 10, 30⟩,
  ⟨329, 1, 8, 10, 36⟩,
  ⟨329, 8, 8, 8, 38⟩,
  ⟨329, 9, 8, 10, 52⟩,
  ⟨329, 64, 8, 8, 38⟩,
  ⟨329, 65, 8, 10, 54⟩,
  ⟨329, 72, 8, 8, 54⟩,
  ⟨329, 73, 8, 10, 54⟩,
  ⟨329, 256, 8, 8, 38⟩,
  ⟨329, 264, 8, 8, 56⟩,
  ⟨329, 320, 8, 8, 58⟩,
  ⟨329, 328, 8, 10, 58⟩]

theorem erdos1011PriceS10A5L9Range323Keys : erdos1011PriceS10A5L9Range323Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range323Domain 323 7 := by decide +kernel

theorem erdos1011PriceS10A5L9Range323Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range323Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range323 {R J : Nat}
    (hR : 323 ≤ R ∧ R < 330) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range323Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range323Keys erdos1011PriceS10A5L9Range323Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range323
