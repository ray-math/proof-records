import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range407Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range407Table : List Erdos1011PriceWitness := [
  ⟨407, 1, 4, 6, 36⟩,
  ⟨407, 2, 4, 6, 36⟩,
  ⟨407, 4, 6, 4, 34⟩,
  ⟨407, 5, 4, 6, 54⟩,
  ⟨407, 16, 6, 2, 34⟩,
  ⟨407, 17, 4, 6, 54⟩,
  ⟨407, 18, 4, 6, 54⟩,
  ⟨407, 20, 4, 4, 56⟩,
  ⟨407, 21, 4, 6, 66⟩,
  ⟨407, 128, 6, 4, 36⟩,
  ⟨407, 129, 4, 6, 54⟩,
  ⟨407, 130, 4, 6, 54⟩,
  ⟨407, 132, 4, 4, 56⟩,
  ⟨407, 133, 4, 6, 66⟩,
  ⟨407, 144, 4, 4, 54⟩,
  ⟨407, 145, 4, 6, 64⟩,
  ⟨407, 146, 4, 6, 64⟩,
  ⟨407, 148, 4, 6, 66⟩,
  ⟨407, 149, 4, 6, 72⟩,
  ⟨407, 256, 4, 6, 36⟩,
  ⟨407, 258, 4, 6, 54⟩,
  ⟨407, 260, 4, 6, 54⟩,
  ⟨407, 272, 4, 6, 54⟩,
  ⟨407, 274, 4, 6, 66⟩,
  ⟨407, 276, 4, 6, 66⟩,
  ⟨408, 8, 6, 6, 28⟩,
  ⟨408, 16, 6, 6, 28⟩,
  ⟨408, 128, 6, 6, 28⟩,
  ⟨408, 136, 6, 8, 42⟩,
  ⟨408, 144, 6, 8, 40⟩,
  ⟨408, 256, 6, 6, 28⟩,
  ⟨408, 264, 6, 6, 44⟩,
  ⟨408, 272, 6, 8, 42⟩,
  ⟨409, 1, 6, 6, 30⟩,
  ⟨409, 8, 6, 6, 30⟩,
  ⟨409, 9, 6, 6, 48⟩,
  ⟨409, 16, 6, 6, 30⟩,
  ⟨409, 17, 6, 6, 50⟩,
  ⟨409, 128, 6, 6, 30⟩,
  ⟨409, 129, 6, 6, 50⟩,
  ⟨409, 136, 6, 6, 50⟩,
  ⟨409, 137, 4, 6, 60⟩,
  ⟨409, 144, 6, 6, 48⟩,
  ⟨409, 145, 4, 6, 60⟩,
  ⟨409, 256, 6, 6, 30⟩,
  ⟨409, 264, 4, 6, 52⟩,
  ⟨409, 272, 4, 6, 52⟩,
  ⟨410, 2, 6, 4, 32⟩,
  ⟨410, 8, 6, 6, 34⟩,
  ⟨410, 10, 6, 6, 52⟩,
  ⟨410, 16, 6, 6, 34⟩,
  ⟨410, 18, 6, 6, 52⟩,
  ⟨410, 128, 6, 6, 34⟩,
  ⟨410, 130, 6, 6, 52⟩,
  ⟨410, 136, 4, 6, 54⟩,
  ⟨410, 138, 4, 6, 62⟩,
  ⟨410, 144, 4, 8, 48⟩,
  ⟨410, 146, 4, 6, 56⟩,
  ⟨410, 256, 6, 6, 34⟩,
  ⟨410, 258, 6, 6, 52⟩,
  ⟨410, 264, 6, 6, 52⟩,
  ⟨410, 266, 6, 6, 62⟩,
  ⟨410, 272, 4, 6, 54⟩,
  ⟨410, 274, 4, 6, 62⟩]

theorem erdos1011PriceS9A4L9Range407Keys : erdos1011PriceS9A4L9Range407Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range407Domain 407 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range407Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range407Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range407 {R J : Nat}
    (hR : 407 ≤ R ∧ R < 411) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range407Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range407Keys erdos1011PriceS9A4L9Range407Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range407
