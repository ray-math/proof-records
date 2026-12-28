import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range115Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range115Table : List Erdos1011PriceWitness := [
  ⟨115, 1, 6, 6, 30⟩,
  ⟨115, 2, 6, 6, 30⟩,
  ⟨115, 16, 6, 6, 30⟩,
  ⟨115, 17, 6, 6, 50⟩,
  ⟨115, 18, 6, 6, 48⟩,
  ⟨115, 32, 6, 6, 30⟩,
  ⟨115, 33, 4, 6, 52⟩,
  ⟨115, 34, 4, 6, 52⟩,
  ⟨115, 64, 6, 6, 30⟩,
  ⟨115, 65, 6, 6, 48⟩,
  ⟨115, 66, 6, 6, 50⟩,
  ⟨115, 80, 6, 6, 50⟩,
  ⟨115, 81, 4, 6, 60⟩,
  ⟨115, 82, 4, 6, 60⟩,
  ⟨116, 4, 8, 4, 30⟩,
  ⟨116, 16, 8, 6, 30⟩,
  ⟨116, 20, 6, 6, 46⟩,
  ⟨116, 32, 6, 8, 28⟩,
  ⟨116, 36, 6, 8, 42⟩,
  ⟨116, 64, 6, 6, 32⟩,
  ⟨116, 68, 6, 6, 44⟩,
  ⟨116, 80, 6, 6, 46⟩,
  ⟨116, 84, 6, 8, 48⟩,
  ⟨117, 1, 6, 4, 36⟩,
  ⟨117, 4, 6, 4, 34⟩,
  ⟨117, 5, 6, 4, 54⟩,
  ⟨117, 16, 6, 6, 36⟩,
  ⟨117, 17, 6, 6, 54⟩,
  ⟨117, 20, 6, 6, 54⟩,
  ⟨117, 21, 6, 6, 62⟩,
  ⟨117, 32, 6, 8, 34⟩,
  ⟨117, 33, 4, 8, 54⟩,
  ⟨117, 36, 6, 6, 54⟩,
  ⟨117, 37, 4, 8, 62⟩,
  ⟨117, 64, 6, 6, 36⟩,
  ⟨117, 65, 6, 6, 54⟩,
  ⟨117, 68, 6, 6, 54⟩,
  ⟨117, 69, 6, 6, 60⟩,
  ⟨117, 80, 6, 6, 56⟩,
  ⟨117, 81, 6, 6, 62⟩,
  ⟨117, 84, 6, 6, 64⟩,
  ⟨117, 85, 6, 8, 60⟩,
  ⟨118, 2, 6, 6, 32⟩,
  ⟨118, 4, 6, 4, 32⟩,
  ⟨118, 16, 6, 4, 32⟩,
  ⟨118, 18, 6, 6, 50⟩,
  ⟨118, 20, 6, 6, 52⟩,
  ⟨118, 32, 6, 6, 32⟩,
  ⟨118, 34, 4, 8, 48⟩,
  ⟨118, 36, 4, 6, 50⟩,
  ⟨118, 64, 6, 6, 32⟩,
  ⟨118, 66, 6, 6, 52⟩,
  ⟨118, 68, 6, 6, 50⟩,
  ⟨118, 80, 6, 6, 50⟩,
  ⟨118, 82, 4, 6, 60⟩,
  ⟨118, 84, 6, 6, 62⟩,
  ⟨119, 1, 4, 4, 36⟩,
  ⟨119, 2, 4, 6, 34⟩,
  ⟨119, 4, 6, 4, 34⟩,
  ⟨119, 5, 4, 4, 54⟩,
  ⟨119, 16, 6, 4, 34⟩,
  ⟨119, 17, 4, 4, 54⟩,
  ⟨119, 18, 4, 6, 52⟩,
  ⟨119, 20, 4, 4, 56⟩,
  ⟨119, 21, 4, 6, 66⟩,
  ⟨119, 32, 4, 6, 34⟩,
  ⟨119, 33, 4, 6, 52⟩,
  ⟨119, 34, 4, 6, 52⟩,
  ⟨119, 36, 4, 6, 52⟩,
  ⟨119, 37, 4, 6, 64⟩,
  ⟨119, 64, 4, 4, 36⟩,
  ⟨119, 65, 4, 6, 52⟩,
  ⟨119, 66, 4, 6, 52⟩,
  ⟨119, 68, 4, 4, 54⟩,
  ⟨119, 69, 4, 6, 62⟩,
  ⟨119, 80, 4, 4, 54⟩,
  ⟨119, 81, 4, 6, 62⟩,
  ⟨119, 82, 4, 6, 64⟩,
  ⟨119, 84, 4, 6, 66⟩,
  ⟨119, 85, 4, 6, 70⟩]

theorem erdos1011PriceS9A4L9Range115Keys : erdos1011PriceS9A4L9Range115Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range115Domain 115 5 := by decide +kernel

theorem erdos1011PriceS9A4L9Range115Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range115Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range115 {R J : Nat}
    (hR : 115 ≤ R ∧ R < 120) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range115Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range115Keys erdos1011PriceS9A4L9Range115Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range115
