import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range351Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 6, 6, 50⟩,
  ⟨351, 2, 6, 6, 50⟩,
  ⟨351, 4, 6, 6, 50⟩,
  ⟨351, 5, 5, 8, 82⟩,
  ⟨351, 8, 6, 6, 50⟩,
  ⟨351, 9, 4, 8, 82⟩,
  ⟨351, 10, 5, 8, 82⟩,
  ⟨351, 16, 6, 4, 50⟩,
  ⟨351, 17, 6, 6, 82⟩,
  ⟨351, 18, 6, 6, 82⟩,
  ⟨351, 20, 6, 6, 82⟩,
  ⟨351, 21, 4, 8, 100⟩,
  ⟨351, 64, 6, 2, 48⟩,
  ⟨351, 65, 6, 6, 80⟩,
  ⟨351, 66, 6, 6, 80⟩,
  ⟨351, 68, 6, 6, 80⟩,
  ⟨351, 69, 4, 8, 100⟩,
  ⟨351, 72, 6, 6, 80⟩,
  ⟨351, 73, 4, 8, 98⟩,
  ⟨351, 74, 4, 8, 100⟩,
  ⟨351, 80, 6, 4, 80⟩,
  ⟨351, 81, 6, 6, 102⟩,
  ⟨351, 82, 6, 6, 102⟩,
  ⟨351, 84, 6, 6, 102⟩,
  ⟨351, 85, 4, 8, 110⟩,
  ⟨351, 256, 6, 4, 50⟩,
  ⟨351, 258, 6, 6, 82⟩,
  ⟨351, 260, 6, 6, 82⟩,
  ⟨351, 264, 6, 6, 82⟩,
  ⟨351, 266, 4, 8, 100⟩,
  ⟨351, 272, 6, 6, 80⟩,
  ⟨351, 274, 5, 8, 102⟩,
  ⟨351, 276, 5, 8, 102⟩,
  ⟨351, 320, 6, 4, 80⟩,
  ⟨351, 322, 6, 6, 102⟩,
  ⟨351, 324, 6, 6, 102⟩,
  ⟨351, 328, 6, 6, 102⟩,
  ⟨351, 330, 4, 8, 110⟩,
  ⟨351, 336, 6, 6, 100⟩,
  ⟨351, 338, 5, 8, 112⟩,
  ⟨351, 340, 5, 8, 112⟩,
  ⟨352, 32, 8, 10, 28⟩,
  ⟨352, 64, 10, 8, 30⟩,
  ⟨352, 256, 10, 8, 28⟩,
  ⟨352, 288, 8, 10, 38⟩,
  ⟨352, 320, 10, 10, 40⟩,
  ⟨353, 1, 8, 8, 36⟩,
  ⟨353, 32, 8, 8, 36⟩,
  ⟨353, 33, 8, 10, 52⟩,
  ⟨353, 64, 8, 8, 36⟩,
  ⟨353, 65, 8, 8, 54⟩,
  ⟨353, 256, 8, 8, 36⟩,
  ⟨353, 288, 8, 8, 54⟩,
  ⟨353, 320, 8, 10, 56⟩,
  ⟨354, 2, 8, 8, 38⟩,
  ⟨354, 32, 8, 10, 36⟩,
  ⟨354, 34, 8, 10, 54⟩,
  ⟨354, 64, 8, 8, 38⟩,
  ⟨354, 66, 8, 8, 54⟩,
  ⟨354, 256, 8, 6, 38⟩,
  ⟨354, 258, 8, 8, 54⟩,
  ⟨354, 288, 8, 8, 54⟩,
  ⟨354, 290, 8, 10, 56⟩,
  ⟨354, 320, 8, 8, 56⟩,
  ⟨354, 322, 8, 10, 58⟩,
  ⟨355, 1, 8, 8, 42⟩,
  ⟨355, 2, 8, 8, 42⟩,
  ⟨355, 32, 8, 8, 42⟩,
  ⟨355, 33, 6, 10, 64⟩,
  ⟨355, 34, 8, 8, 68⟩,
  ⟨355, 64, 8, 6, 42⟩,
  ⟨355, 65, 6, 8, 66⟩,
  ⟨355, 66, 8, 8, 66⟩,
  ⟨355, 256, 8, 6, 42⟩,
  ⟨355, 258, 8, 8, 66⟩,
  ⟨355, 288, 8, 8, 66⟩,
  ⟨355, 290, 8, 8, 78⟩,
  ⟨355, 320, 8, 8, 68⟩,
  ⟨355, 322, 8, 8, 80⟩]

theorem erdos1011PriceS10A5L9Range351Keys : erdos1011PriceS10A5L9Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range351Domain 351 5 := by decide +kernel

theorem erdos1011PriceS10A5L9Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 356) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range351Keys erdos1011PriceS10A5L9Range351Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range351
