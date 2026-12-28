import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range351Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range351Table : List Erdos1011PriceWitness := [
  ⟨351, 1, 4, 4, 36⟩,
  ⟨351, 2, 4, 4, 36⟩,
  ⟨351, 4, 4, 4, 36⟩,
  ⟨351, 5, 3, 6, 58⟩,
  ⟨351, 8, 4, 4, 36⟩,
  ⟨351, 9, 3, 6, 56⟩,
  ⟨351, 10, 3, 6, 58⟩,
  ⟨351, 16, 4, 2, 36⟩,
  ⟨351, 17, 4, 4, 58⟩,
  ⟨351, 18, 4, 4, 58⟩,
  ⟨351, 20, 4, 4, 58⟩,
  ⟨351, 21, 3, 6, 71⟩,
  ⟨351, 64, 4, 0, 34⟩,
  ⟨351, 65, 4, 4, 56⟩,
  ⟨351, 66, 4, 4, 56⟩,
  ⟨351, 68, 4, 4, 56⟩,
  ⟨351, 69, 3, 6, 70⟩,
  ⟨351, 72, 4, 4, 56⟩,
  ⟨351, 73, 3, 6, 68⟩,
  ⟨351, 74, 3, 6, 70⟩,
  ⟨351, 80, 4, 2, 56⟩,
  ⟨351, 81, 3, 5, 72⟩,
  ⟨351, 82, 4, 4, 72⟩,
  ⟨351, 84, 4, 4, 72⟩,
  ⟨351, 85, 3, 6, 79⟩,
  ⟨351, 256, 4, 2, 36⟩,
  ⟨351, 258, 4, 4, 58⟩,
  ⟨351, 260, 4, 4, 58⟩,
  ⟨351, 264, 4, 4, 58⟩,
  ⟨351, 266, 3, 6, 71⟩,
  ⟨351, 272, 4, 4, 56⟩,
  ⟨351, 274, 4, 6, 72⟩,
  ⟨351, 276, 4, 6, 72⟩,
  ⟨351, 320, 4, 2, 56⟩,
  ⟨351, 322, 4, 4, 72⟩,
  ⟨351, 324, 4, 4, 72⟩,
  ⟨351, 328, 3, 5, 72⟩,
  ⟨351, 330, 3, 6, 79⟩,
  ⟨351, 336, 4, 4, 70⟩,
  ⟨351, 338, 4, 6, 80⟩,
  ⟨351, 340, 4, 6, 80⟩,
  ⟨352, 32, 6, 8, 22⟩,
  ⟨352, 64, 8, 6, 24⟩,
  ⟨352, 256, 8, 6, 22⟩,
  ⟨352, 288, 6, 8, 30⟩,
  ⟨352, 320, 8, 8, 32⟩,
  ⟨353, 1, 6, 6, 28⟩,
  ⟨353, 32, 6, 6, 28⟩,
  ⟨353, 33, 6, 8, 40⟩,
  ⟨353, 64, 6, 6, 28⟩,
  ⟨353, 65, 6, 6, 42⟩,
  ⟨353, 256, 6, 6, 28⟩,
  ⟨353, 288, 6, 6, 42⟩,
  ⟨353, 320, 6, 8, 44⟩,
  ⟨354, 2, 6, 6, 30⟩,
  ⟨354, 32, 6, 8, 28⟩,
  ⟨354, 34, 6, 8, 42⟩,
  ⟨354, 64, 6, 6, 30⟩,
  ⟨354, 66, 6, 6, 42⟩,
  ⟨354, 256, 6, 4, 30⟩,
  ⟨354, 258, 6, 6, 42⟩,
  ⟨354, 288, 6, 6, 42⟩,
  ⟨354, 290, 6, 8, 44⟩,
  ⟨354, 320, 6, 6, 44⟩,
  ⟨354, 322, 6, 8, 46⟩,
  ⟨355, 1, 6, 6, 32⟩,
  ⟨355, 2, 6, 6, 32⟩,
  ⟨355, 32, 6, 6, 32⟩,
  ⟨355, 33, 4, 8, 48⟩,
  ⟨355, 34, 6, 6, 52⟩,
  ⟨355, 64, 6, 4, 32⟩,
  ⟨355, 65, 4, 6, 50⟩,
  ⟨355, 66, 6, 6, 50⟩,
  ⟨355, 256, 6, 4, 32⟩,
  ⟨355, 258, 6, 6, 50⟩,
  ⟨355, 288, 6, 6, 50⟩,
  ⟨355, 290, 4, 6, 60⟩,
  ⟨355, 320, 6, 6, 52⟩,
  ⟨355, 322, 6, 6, 62⟩]

theorem erdos1011PriceS9A4L9Range351Keys : erdos1011PriceS9A4L9Range351Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range351Domain 351 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range351Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range351Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range351 {R J : Nat}
    (hR : 351 ≤ R ∧ R < 356) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range351Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range351Keys erdos1011PriceS9A4L9Range351Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range351
