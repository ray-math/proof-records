import ProofLab.Erdos1011PriceS9A5L7Base

def erdos1011PriceS9A5L7Range407Domain : List Nat := (erdos1011CapUniverse 9 7 5).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A5L7Range407Table : List Erdos1011PriceWitness := [
  ⟨407, 1, 6, 4, 36⟩,
  ⟨407, 2, 4, 6, 36⟩,
  ⟨407, 4, 6, 4, 34⟩,
  ⟨407, 5, 4, 4, 56⟩,
  ⟨407, 16, 6, 2, 34⟩,
  ⟨407, 17, 4, 4, 54⟩,
  ⟨407, 18, 4, 6, 54⟩,
  ⟨407, 20, 4, 4, 56⟩,
  ⟨407, 21, 4, 6, 66⟩,
  ⟨407, 128, 4, 6, 36⟩,
  ⟨407, 129, 4, 6, 54⟩,
  ⟨407, 130, 4, 6, 54⟩,
  ⟨407, 132, 4, 6, 54⟩,
  ⟨407, 133, 4, 6, 66⟩,
  ⟨407, 144, 4, 6, 54⟩,
  ⟨407, 145, 4, 6, 64⟩,
  ⟨407, 146, 4, 6, 66⟩,
  ⟨407, 148, 4, 6, 66⟩,
  ⟨407, 149, 4, 6, 72⟩,
  ⟨407, 256, 4, 6, 36⟩,
  ⟨407, 257, 4, 6, 54⟩,
  ⟨407, 258, 4, 6, 54⟩,
  ⟨407, 260, 4, 6, 54⟩,
  ⟨407, 261, 4, 6, 66⟩,
  ⟨407, 272, 4, 6, 54⟩,
  ⟨407, 273, 4, 6, 64⟩,
  ⟨407, 274, 4, 6, 66⟩,
  ⟨407, 276, 4, 6, 66⟩,
  ⟨407, 277, 4, 6, 72⟩,
  ⟨407, 384, 4, 6, 54⟩,
  ⟨407, 385, 3, 8, 65⟩,
  ⟨407, 386, 3, 8, 63⟩,
  ⟨407, 388, 3, 8, 66⟩,
  ⟨407, 389, 2, 8, 70⟩,
  ⟨407, 400, 4, 6, 66⟩,
  ⟨407, 401, 2, 8, 68⟩,
  ⟨407, 402, 2, 8, 68⟩,
  ⟨407, 404, 2, 8, 72⟩,
  ⟨407, 405, 2, 8, 72⟩,
  ⟨408, 8, 6, 6, 28⟩,
  ⟨408, 16, 6, 6, 28⟩,
  ⟨408, 128, 6, 6, 28⟩,
  ⟨408, 136, 6, 8, 42⟩,
  ⟨408, 144, 6, 8, 42⟩,
  ⟨408, 256, 6, 6, 28⟩,
  ⟨408, 264, 6, 8, 42⟩,
  ⟨408, 272, 6, 8, 42⟩,
  ⟨408, 384, 6, 8, 42⟩,
  ⟨408, 392, 4, 10, 48⟩,
  ⟨408, 400, 4, 10, 48⟩,
  ⟨409, 1, 6, 4, 30⟩,
  ⟨409, 8, 6, 6, 30⟩,
  ⟨409, 9, 6, 6, 48⟩,
  ⟨409, 16, 6, 6, 30⟩,
  ⟨409, 17, 6, 6, 48⟩,
  ⟨409, 128, 6, 6, 30⟩,
  ⟨409, 129, 6, 6, 50⟩,
  ⟨409, 136, 6, 6, 52⟩,
  ⟨409, 137, 4, 8, 60⟩,
  ⟨409, 144, 6, 6, 52⟩,
  ⟨409, 145, 4, 8, 60⟩,
  ⟨409, 256, 6, 6, 30⟩,
  ⟨409, 257, 6, 6, 50⟩,
  ⟨409, 264, 6, 6, 52⟩,
  ⟨409, 265, 4, 8, 60⟩,
  ⟨409, 272, 6, 6, 52⟩,
  ⟨409, 273, 4, 8, 60⟩,
  ⟨409, 384, 4, 8, 50⟩,
  ⟨409, 385, 4, 8, 58⟩,
  ⟨409, 392, 4, 8, 58⟩,
  ⟨409, 393, 4, 8, 60⟩,
  ⟨409, 400, 4, 8, 58⟩,
  ⟨409, 401, 4, 8, 60⟩]

theorem erdos1011PriceS9A5L7Range407Keys : erdos1011PriceS9A5L7Range407Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A5L7Range407Domain 407 3 := by decide +kernel

theorem erdos1011PriceS9A5L7Range407Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 7 5) erdos1011PriceS9A5L7Limit erdos1011PriceS9A5L7Bad erdos1011PriceS9A5L7Range407Table = true := by
  decide +kernel

theorem erdos1011PriceS9A5L7Range407 {R J : Nat}
    (hR : 407 ≤ R ∧ R < 410) (hJ : J ∈ erdos1011CapUniverse 9 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS9A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A5L7Range407Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A5L7Range407Keys erdos1011PriceS9A5L7Range407Check hR hJdom hsub

#print axioms erdos1011PriceS9A5L7Range407
