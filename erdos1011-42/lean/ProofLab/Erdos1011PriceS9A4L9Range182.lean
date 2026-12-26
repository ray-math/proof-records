import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range182Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range182Table : List Erdos1011PriceWitness := [
  ⟨182, 2, 6, 6, 32⟩,
  ⟨182, 4, 6, 6, 32⟩,
  ⟨182, 16, 6, 6, 32⟩,
  ⟨182, 18, 4, 6, 50⟩,
  ⟨182, 20, 6, 6, 54⟩,
  ⟨182, 32, 6, 6, 32⟩,
  ⟨182, 34, 4, 6, 50⟩,
  ⟨182, 36, 6, 6, 50⟩,
  ⟨182, 128, 6, 4, 32⟩,
  ⟨182, 130, 4, 6, 50⟩,
  ⟨182, 132, 6, 6, 50⟩,
  ⟨182, 144, 6, 6, 50⟩,
  ⟨182, 146, 4, 6, 54⟩,
  ⟨182, 148, 4, 6, 62⟩,
  ⟨182, 160, 6, 6, 52⟩,
  ⟨182, 162, 4, 8, 56⟩,
  ⟨182, 164, 4, 6, 60⟩,
  ⟨183, 1, 6, 4, 38⟩,
  ⟨183, 2, 4, 6, 36⟩,
  ⟨183, 4, 6, 4, 38⟩,
  ⟨183, 5, 4, 6, 58⟩,
  ⟨183, 16, 6, 4, 38⟩,
  ⟨183, 17, 4, 6, 58⟩,
  ⟨183, 18, 4, 6, 54⟩,
  ⟨183, 20, 4, 6, 60⟩,
  ⟨183, 21, 4, 6, 70⟩,
  ⟨183, 32, 6, 4, 38⟩,
  ⟨183, 33, 4, 6, 58⟩,
  ⟨183, 34, 4, 6, 54⟩,
  ⟨183, 36, 4, 6, 58⟩,
  ⟨183, 37, 4, 6, 66⟩,
  ⟨183, 128, 6, 2, 36⟩,
  ⟨183, 129, 4, 4, 60⟩,
  ⟨183, 130, 4, 6, 54⟩,
  ⟨183, 132, 4, 4, 58⟩,
  ⟨183, 133, 4, 6, 68⟩,
  ⟨183, 144, 4, 4, 58⟩,
  ⟨183, 145, 4, 6, 68⟩,
  ⟨183, 146, 3, 6, 64⟩,
  ⟨183, 148, 4, 6, 70⟩,
  ⟨183, 149, 4, 6, 74⟩,
  ⟨183, 160, 4, 4, 60⟩,
  ⟨183, 161, 4, 6, 70⟩,
  ⟨183, 162, 4, 6, 66⟩,
  ⟨183, 164, 4, 6, 68⟩,
  ⟨183, 165, 4, 6, 72⟩,
  ⟨184, 8, 6, 6, 32⟩,
  ⟨184, 16, 6, 8, 28⟩,
  ⟨184, 32, 8, 6, 30⟩,
  ⟨184, 40, 6, 6, 46⟩,
  ⟨184, 128, 8, 4, 30⟩,
  ⟨184, 136, 6, 6, 44⟩,
  ⟨184, 144, 6, 8, 42⟩,
  ⟨184, 160, 6, 6, 46⟩,
  ⟨184, 168, 6, 8, 48⟩,
  ⟨185, 1, 6, 4, 36⟩,
  ⟨185, 8, 6, 6, 36⟩,
  ⟨185, 9, 6, 6, 54⟩,
  ⟨185, 16, 6, 8, 34⟩,
  ⟨185, 17, 4, 8, 54⟩,
  ⟨185, 32, 6, 6, 36⟩,
  ⟨185, 33, 6, 6, 54⟩,
  ⟨185, 40, 6, 6, 56⟩,
  ⟨185, 41, 6, 6, 62⟩,
  ⟨185, 128, 6, 4, 34⟩,
  ⟨185, 129, 6, 4, 54⟩,
  ⟨185, 136, 6, 6, 54⟩,
  ⟨185, 137, 6, 6, 60⟩,
  ⟨185, 144, 6, 6, 54⟩,
  ⟨185, 145, 4, 8, 62⟩,
  ⟨185, 160, 6, 6, 54⟩,
  ⟨185, 161, 6, 6, 62⟩,
  ⟨185, 168, 6, 6, 64⟩,
  ⟨185, 169, 6, 8, 60⟩]

theorem erdos1011PriceS9A4L9Range182Keys : erdos1011PriceS9A4L9Range182Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range182Domain 182 4 := by decide +kernel

theorem erdos1011PriceS9A4L9Range182Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range182Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range182 {R J : Nat}
    (hR : 182 ≤ R ∧ R < 186) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range182Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range182Keys erdos1011PriceS9A4L9Range182Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range182
