import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range250Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range250Table : List Erdos1011PriceWitness := [
  ⟨250, 2, 6, 2, 34⟩,
  ⟨250, 8, 6, 4, 34⟩,
  ⟨250, 10, 4, 4, 56⟩,
  ⟨250, 16, 4, 6, 36⟩,
  ⟨250, 18, 4, 6, 54⟩,
  ⟨250, 32, 4, 6, 36⟩,
  ⟨250, 34, 4, 6, 54⟩,
  ⟨250, 40, 4, 6, 54⟩,
  ⟨250, 42, 4, 6, 66⟩,
  ⟨250, 64, 4, 6, 36⟩,
  ⟨250, 66, 4, 6, 54⟩,
  ⟨250, 72, 4, 6, 54⟩,
  ⟨250, 74, 4, 6, 66⟩,
  ⟨250, 80, 4, 6, 54⟩,
  ⟨250, 82, 4, 6, 66⟩,
  ⟨250, 128, 6, 4, 36⟩,
  ⟨250, 130, 4, 4, 54⟩,
  ⟨250, 136, 4, 4, 56⟩,
  ⟨250, 138, 4, 6, 66⟩,
  ⟨250, 144, 4, 6, 54⟩,
  ⟨250, 146, 4, 6, 64⟩,
  ⟨250, 160, 4, 6, 54⟩,
  ⟨250, 162, 4, 6, 64⟩,
  ⟨250, 168, 4, 6, 66⟩,
  ⟨250, 170, 4, 6, 72⟩,
  ⟨251, 1, 4, 2, 34⟩,
  ⟨251, 2, 4, 2, 34⟩,
  ⟨251, 8, 4, 2, 34⟩,
  ⟨251, 9, 4, 4, 54⟩,
  ⟨251, 10, 4, 4, 56⟩,
  ⟨251, 16, 4, 4, 34⟩,
  ⟨251, 17, 3, 5, 55⟩,
  ⟨251, 18, 3, 5, 55⟩,
  ⟨251, 32, 4, 4, 34⟩,
  ⟨251, 33, 4, 4, 56⟩,
  ⟨251, 34, 4, 4, 56⟩,
  ⟨251, 40, 4, 4, 56⟩,
  ⟨251, 41, 3, 6, 68⟩,
  ⟨251, 42, 3, 6, 70⟩,
  ⟨251, 64, 4, 4, 34⟩,
  ⟨251, 65, 3, 5, 55⟩,
  ⟨251, 66, 3, 5, 55⟩,
  ⟨251, 72, 3, 5, 55⟩,
  ⟨251, 73, 3, 6, 66⟩,
  ⟨251, 74, 3, 6, 68⟩,
  ⟨251, 80, 3, 6, 53⟩,
  ⟨251, 81, 3, 6, 66⟩,
  ⟨251, 82, 3, 6, 66⟩,
  ⟨251, 128, 4, 2, 34⟩,
  ⟨251, 129, 4, 4, 56⟩,
  ⟨251, 130, 4, 4, 54⟩,
  ⟨251, 136, 4, 4, 54⟩,
  ⟨251, 137, 4, 4, 70⟩,
  ⟨251, 138, 4, 4, 70⟩,
  ⟨251, 144, 3, 5, 55⟩,
  ⟨251, 145, 3, 6, 68⟩,
  ⟨251, 146, 3, 6, 66⟩,
  ⟨251, 160, 4, 4, 56⟩,
  ⟨251, 161, 3, 6, 70⟩,
  ⟨251, 162, 3, 6, 68⟩,
  ⟨251, 168, 3, 6, 68⟩,
  ⟨251, 169, 3, 6, 77⟩,
  ⟨251, 170, 3, 6, 77⟩]

theorem erdos1011PriceS9A4L9Range250Keys : erdos1011PriceS9A4L9Range250Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range250Domain 250 2 := by decide +kernel

theorem erdos1011PriceS9A4L9Range250Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range250Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range250 {R J : Nat}
    (hR : 250 ≤ R ∧ R < 252) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range250Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range250Keys erdos1011PriceS9A4L9Range250Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range250
