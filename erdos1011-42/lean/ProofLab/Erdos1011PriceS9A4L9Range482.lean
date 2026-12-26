import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range482Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range482Table : List Erdos1011PriceWitness := [
  ⟨482, 2, 6, 4, 32⟩,
  ⟨482, 32, 6, 6, 34⟩,
  ⟨482, 34, 6, 6, 52⟩,
  ⟨482, 64, 6, 6, 34⟩,
  ⟨482, 66, 6, 6, 52⟩,
  ⟨482, 128, 6, 6, 34⟩,
  ⟨482, 130, 6, 6, 52⟩,
  ⟨482, 160, 4, 8, 54⟩,
  ⟨482, 162, 4, 8, 62⟩,
  ⟨482, 256, 6, 4, 34⟩,
  ⟨482, 258, 6, 6, 52⟩,
  ⟨482, 288, 6, 6, 52⟩,
  ⟨482, 290, 6, 6, 60⟩,
  ⟨482, 320, 6, 6, 54⟩,
  ⟨482, 322, 6, 8, 62⟩,
  ⟨483, 1, 4, 4, 32⟩,
  ⟨483, 2, 4, 4, 32⟩,
  ⟨483, 32, 4, 4, 32⟩,
  ⟨483, 33, 4, 6, 50⟩,
  ⟨483, 34, 4, 4, 50⟩,
  ⟨483, 64, 4, 4, 32⟩,
  ⟨483, 65, 4, 6, 50⟩,
  ⟨483, 66, 4, 6, 50⟩,
  ⟨483, 128, 4, 4, 32⟩,
  ⟨483, 129, 4, 6, 50⟩,
  ⟨483, 130, 4, 6, 50⟩,
  ⟨483, 160, 4, 6, 50⟩,
  ⟨483, 161, 4, 6, 64⟩,
  ⟨483, 162, 4, 6, 62⟩,
  ⟨483, 256, 4, 4, 32⟩,
  ⟨483, 258, 4, 6, 50⟩,
  ⟨483, 288, 4, 6, 50⟩,
  ⟨483, 290, 4, 6, 62⟩,
  ⟨483, 320, 4, 6, 50⟩,
  ⟨483, 322, 4, 6, 64⟩,
  ⟨484, 4, 6, 4, 30⟩,
  ⟨484, 32, 6, 6, 30⟩,
  ⟨484, 36, 6, 6, 48⟩,
  ⟨484, 64, 6, 6, 30⟩,
  ⟨484, 68, 6, 6, 50⟩,
  ⟨484, 128, 6, 6, 30⟩,
  ⟨484, 132, 6, 6, 50⟩,
  ⟨484, 160, 6, 6, 52⟩,
  ⟨484, 164, 4, 8, 60⟩,
  ⟨484, 256, 6, 6, 30⟩,
  ⟨484, 260, 6, 6, 48⟩,
  ⟨484, 288, 6, 6, 50⟩,
  ⟨484, 292, 6, 6, 56⟩,
  ⟨484, 320, 6, 6, 52⟩,
  ⟨484, 324, 4, 8, 60⟩,
  ⟨485, 1, 6, 4, 34⟩,
  ⟨485, 4, 6, 2, 34⟩,
  ⟨485, 5, 4, 4, 56⟩,
  ⟨485, 32, 6, 4, 36⟩,
  ⟨485, 33, 4, 4, 56⟩,
  ⟨485, 36, 4, 4, 54⟩,
  ⟨485, 37, 4, 6, 66⟩,
  ⟨485, 64, 4, 6, 36⟩,
  ⟨485, 65, 4, 6, 54⟩,
  ⟨485, 68, 4, 6, 54⟩,
  ⟨485, 69, 4, 6, 66⟩,
  ⟨485, 128, 4, 6, 36⟩,
  ⟨485, 129, 4, 6, 54⟩,
  ⟨485, 132, 4, 6, 54⟩,
  ⟨485, 133, 4, 6, 66⟩,
  ⟨485, 160, 4, 6, 54⟩,
  ⟨485, 161, 4, 6, 66⟩,
  ⟨485, 164, 4, 6, 64⟩,
  ⟨485, 165, 4, 6, 72⟩,
  ⟨485, 256, 4, 6, 36⟩,
  ⟨485, 260, 4, 6, 54⟩,
  ⟨485, 288, 4, 6, 54⟩,
  ⟨485, 292, 4, 6, 64⟩,
  ⟨485, 320, 4, 6, 54⟩,
  ⟨485, 324, 4, 6, 66⟩]

theorem erdos1011PriceS9A4L9Range482Keys : erdos1011PriceS9A4L9Range482Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range482Domain 482 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range482Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range482Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range482 {R J : Nat}
    (hR : 482 ≤ R ∧ R < 486) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range482Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range482Keys erdos1011PriceS9A4L9Range482Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range482
