import ProofLab.Erdos1011PriceS9A4L9Base

def erdos1011PriceS9A4L9Range156Domain : List Nat := (erdos1011CapUniverse 9 9 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L9Range156Table : List Erdos1011PriceWitness := [
  ⟨156, 4, 6, 6, 30⟩,
  ⟨156, 8, 6, 8, 28⟩,
  ⟨156, 16, 6, 6, 30⟩,
  ⟨156, 20, 6, 8, 44⟩,
  ⟨156, 128, 6, 6, 30⟩,
  ⟨156, 132, 6, 6, 44⟩,
  ⟨156, 136, 6, 8, 42⟩,
  ⟨156, 144, 6, 6, 42⟩,
  ⟨156, 148, 6, 8, 46⟩,
  ⟨157, 1, 6, 4, 34⟩,
  ⟨157, 4, 6, 6, 36⟩,
  ⟨157, 5, 6, 6, 54⟩,
  ⟨157, 8, 6, 8, 34⟩,
  ⟨157, 9, 6, 6, 54⟩,
  ⟨157, 16, 6, 6, 36⟩,
  ⟨157, 17, 6, 6, 54⟩,
  ⟨157, 20, 6, 6, 56⟩,
  ⟨157, 21, 6, 6, 64⟩,
  ⟨157, 128, 6, 4, 36⟩,
  ⟨157, 129, 6, 4, 54⟩,
  ⟨157, 132, 6, 6, 54⟩,
  ⟨157, 133, 6, 6, 62⟩,
  ⟨157, 136, 4, 8, 54⟩,
  ⟨157, 137, 4, 8, 62⟩,
  ⟨157, 144, 6, 6, 54⟩,
  ⟨157, 145, 6, 6, 60⟩,
  ⟨157, 148, 6, 6, 62⟩,
  ⟨157, 149, 6, 8, 60⟩,
  ⟨158, 2, 6, 6, 30⟩,
  ⟨158, 4, 6, 6, 30⟩,
  ⟨158, 8, 6, 6, 30⟩,
  ⟨158, 10, 6, 6, 52⟩,
  ⟨158, 16, 6, 6, 30⟩,
  ⟨158, 18, 6, 6, 50⟩,
  ⟨158, 20, 6, 6, 52⟩,
  ⟨158, 128, 6, 4, 30⟩,
  ⟨158, 130, 6, 6, 48⟩,
  ⟨158, 132, 6, 6, 50⟩,
  ⟨158, 136, 6, 6, 50⟩,
  ⟨158, 138, 4, 8, 60⟩,
  ⟨158, 144, 6, 6, 48⟩,
  ⟨158, 146, 6, 6, 56⟩,
  ⟨158, 148, 4, 8, 60⟩,
  ⟨159, 1, 6, 4, 34⟩,
  ⟨159, 2, 4, 6, 36⟩,
  ⟨159, 4, 4, 6, 36⟩,
  ⟨159, 5, 4, 6, 54⟩,
  ⟨159, 8, 4, 6, 36⟩,
  ⟨159, 9, 4, 6, 54⟩,
  ⟨159, 10, 4, 6, 54⟩,
  ⟨159, 16, 6, 4, 36⟩,
  ⟨159, 17, 4, 4, 56⟩,
  ⟨159, 18, 4, 6, 54⟩,
  ⟨159, 20, 4, 6, 54⟩,
  ⟨159, 21, 4, 6, 66⟩,
  ⟨159, 128, 6, 2, 34⟩,
  ⟨159, 129, 4, 4, 56⟩,
  ⟨159, 130, 4, 6, 54⟩,
  ⟨159, 132, 4, 6, 54⟩,
  ⟨159, 133, 4, 6, 66⟩,
  ⟨159, 136, 4, 6, 54⟩,
  ⟨159, 137, 4, 6, 66⟩,
  ⟨159, 138, 4, 6, 66⟩,
  ⟨159, 144, 4, 4, 54⟩,
  ⟨159, 145, 4, 6, 66⟩,
  ⟨159, 146, 4, 6, 64⟩,
  ⟨159, 148, 4, 6, 64⟩,
  ⟨159, 149, 4, 6, 72⟩,
  ⟨160, 32, 6, 6, 16⟩,
  ⟨160, 128, 6, 6, 16⟩,
  ⟨160, 160, 0, 8, 16⟩,
  ⟨161, 1, 6, 6, 22⟩,
  ⟨161, 32, 6, 6, 22⟩,
  ⟨161, 33, 6, 6, 28⟩,
  ⟨161, 128, 6, 6, 22⟩,
  ⟨161, 129, 6, 6, 30⟩,
  ⟨161, 160, 6, 6, 30⟩,
  ⟨161, 161, 0, 8, 24⟩]

theorem erdos1011PriceS9A4L9Range156Keys : erdos1011PriceS9A4L9Range156Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L9Range156Domain 156 6 := by decide +kernel

theorem erdos1011PriceS9A4L9Range156Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 9 4) erdos1011PriceS9A4L9Limit erdos1011PriceS9A4L9Bad erdos1011PriceS9A4L9Range156Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L9Range156 {R J : Nat}
    (hR : 156 ≤ R ∧ R < 162) (hJ : J ∈ erdos1011CapUniverse 9 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L9Range156Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L9Range156Keys erdos1011PriceS9A4L9Range156Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L9Range156
