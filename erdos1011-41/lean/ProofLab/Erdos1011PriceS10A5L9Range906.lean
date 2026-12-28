import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range906Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range906Table : List Erdos1011PriceWitness := [
  ⟨906, 2, 8, 4, 40⟩,
  ⟨906, 8, 8, 6, 40⟩,
  ⟨906, 10, 8, 6, 62⟩,
  ⟨906, 128, 8, 8, 42⟩,
  ⟨906, 130, 8, 6, 66⟩,
  ⟨906, 136, 8, 8, 66⟩,
  ⟨906, 138, 8, 8, 74⟩,
  ⟨906, 256, 8, 6, 42⟩,
  ⟨906, 258, 8, 6, 66⟩,
  ⟨906, 264, 8, 6, 64⟩,
  ⟨906, 266, 8, 8, 74⟩,
  ⟨906, 512, 6, 8, 40⟩,
  ⟨906, 514, 6, 8, 60⟩,
  ⟨906, 520, 6, 8, 60⟩,
  ⟨906, 522, 6, 8, 68⟩,
  ⟨906, 640, 6, 10, 58⟩,
  ⟨906, 642, 6, 8, 68⟩,
  ⟨906, 648, 4, 10, 68⟩,
  ⟨906, 650, 6, 10, 66⟩,
  ⟨906, 768, 6, 8, 60⟩,
  ⟨906, 770, 6, 8, 70⟩,
  ⟨906, 776, 6, 8, 68⟩,
  ⟨906, 778, 6, 10, 68⟩,
  ⟨907, 1, 6, 6, 42⟩,
  ⟨907, 2, 6, 4, 42⟩,
  ⟨907, 8, 6, 4, 40⟩,
  ⟨907, 9, 6, 6, 66⟩,
  ⟨907, 10, 6, 6, 66⟩,
  ⟨907, 128, 6, 6, 42⟩,
  ⟨907, 129, 6, 8, 68⟩,
  ⟨907, 130, 6, 6, 66⟩,
  ⟨907, 136, 6, 6, 66⟩,
  ⟨907, 137, 6, 8, 82⟩,
  ⟨907, 138, 6, 6, 80⟩,
  ⟨907, 256, 6, 6, 42⟩,
  ⟨907, 258, 6, 6, 68⟩,
  ⟨907, 264, 6, 6, 66⟩,
  ⟨907, 266, 6, 8, 82⟩,
  ⟨907, 512, 6, 6, 42⟩,
  ⟨907, 513, 4, 8, 68⟩,
  ⟨907, 514, 6, 6, 68⟩,
  ⟨907, 520, 6, 6, 66⟩,
  ⟨907, 521, 4, 8, 80⟩,
  ⟨907, 522, 6, 8, 82⟩,
  ⟨907, 640, 6, 8, 68⟩,
  ⟨907, 641, 4, 8, 80⟩,
  ⟨907, 642, 6, 8, 82⟩,
  ⟨907, 648, 6, 8, 82⟩,
  ⟨907, 649, 4, 8, 86⟩,
  ⟨907, 650, 6, 8, 86⟩,
  ⟨907, 768, 4, 8, 68⟩,
  ⟨907, 770, 4, 8, 80⟩,
  ⟨907, 776, 4, 8, 80⟩,
  ⟨907, 778, 4, 8, 88⟩,
  ⟨908, 4, 6, 6, 38⟩,
  ⟨908, 8, 6, 6, 38⟩,
  ⟨908, 128, 6, 6, 38⟩,
  ⟨908, 132, 6, 8, 58⟩,
  ⟨908, 136, 6, 6, 60⟩,
  ⟨908, 256, 6, 6, 38⟩,
  ⟨908, 260, 6, 8, 56⟩,
  ⟨908, 264, 6, 8, 58⟩,
  ⟨908, 512, 6, 8, 36⟩,
  ⟨908, 516, 6, 8, 56⟩,
  ⟨908, 520, 6, 8, 56⟩,
  ⟨908, 640, 6, 8, 56⟩,
  ⟨908, 644, 6, 8, 68⟩,
  ⟨908, 648, 6, 8, 68⟩,
  ⟨908, 768, 6, 8, 56⟩,
  ⟨908, 772, 6, 8, 66⟩,
  ⟨908, 776, 6, 8, 68⟩]

theorem erdos1011PriceS10A5L9Range906Keys : erdos1011PriceS10A5L9Range906Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range906Domain 906 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range906Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range906Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range906 {R J : Nat}
    (hR : 906 ≤ R ∧ R < 909) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range906Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range906Keys erdos1011PriceS10A5L9Range906Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range906
