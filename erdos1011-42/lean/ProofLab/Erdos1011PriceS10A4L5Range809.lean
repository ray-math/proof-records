import ProofLab.Erdos1011PriceS10A4L5Base

def erdos1011PriceS10A4L5Range809Domain : List Nat := (erdos1011CapUniverse 10 5 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L5Range809Table : List Erdos1011PriceWitness := [
  ⟨809, 1, 8, 6, 40⟩,
  ⟨809, 8, 8, 6, 40⟩,
  ⟨809, 9, 8, 8, 64⟩,
  ⟨809, 32, 8, 8, 40⟩,
  ⟨809, 33, 8, 8, 64⟩,
  ⟨809, 40, 8, 8, 64⟩,
  ⟨809, 41, 8, 8, 72⟩,
  ⟨809, 256, 8, 8, 40⟩,
  ⟨809, 257, 8, 8, 64⟩,
  ⟨809, 264, 8, 8, 64⟩,
  ⟨809, 265, 8, 8, 72⟩,
  ⟨809, 288, 8, 8, 64⟩,
  ⟨809, 289, 8, 8, 72⟩,
  ⟨809, 296, 8, 8, 72⟩,
  ⟨809, 297, 8, 8, 64⟩,
  ⟨809, 512, 8, 8, 40⟩,
  ⟨809, 513, 8, 8, 64⟩,
  ⟨809, 520, 8, 8, 64⟩,
  ⟨809, 521, 8, 8, 72⟩,
  ⟨809, 544, 8, 8, 64⟩,
  ⟨809, 545, 8, 8, 72⟩,
  ⟨809, 552, 8, 8, 72⟩,
  ⟨809, 553, 8, 8, 64⟩,
  ⟨809, 768, 8, 8, 64⟩,
  ⟨809, 769, 8, 8, 72⟩,
  ⟨809, 776, 8, 8, 72⟩,
  ⟨809, 777, 8, 8, 64⟩,
  ⟨809, 800, 6, 8, 64⟩,
  ⟨809, 801, 4, 8, 58⟩,
  ⟨809, 808, 4, 8, 58⟩,
  ⟨810, 2, 8, 6, 40⟩,
  ⟨810, 8, 8, 6, 40⟩,
  ⟨810, 10, 8, 8, 64⟩,
  ⟨810, 32, 8, 8, 40⟩,
  ⟨810, 34, 8, 8, 64⟩,
  ⟨810, 40, 8, 8, 64⟩,
  ⟨810, 42, 8, 8, 72⟩,
  ⟨810, 256, 8, 8, 40⟩,
  ⟨810, 258, 8, 8, 64⟩,
  ⟨810, 264, 8, 8, 64⟩,
  ⟨810, 266, 8, 8, 72⟩,
  ⟨810, 288, 8, 8, 64⟩,
  ⟨810, 290, 8, 8, 72⟩,
  ⟨810, 296, 8, 8, 72⟩,
  ⟨810, 298, 8, 8, 64⟩,
  ⟨810, 512, 8, 8, 40⟩,
  ⟨810, 514, 8, 8, 64⟩,
  ⟨810, 520, 8, 8, 64⟩,
  ⟨810, 522, 8, 8, 72⟩,
  ⟨810, 544, 8, 8, 64⟩,
  ⟨810, 546, 8, 8, 72⟩,
  ⟨810, 552, 8, 8, 72⟩,
  ⟨810, 554, 8, 8, 64⟩,
  ⟨810, 768, 8, 8, 64⟩,
  ⟨810, 770, 8, 8, 72⟩,
  ⟨810, 776, 8, 8, 72⟩,
  ⟨810, 778, 8, 8, 64⟩,
  ⟨810, 800, 6, 8, 64⟩,
  ⟨810, 802, 4, 8, 58⟩,
  ⟨810, 808, 4, 8, 58⟩]

theorem erdos1011PriceS10A4L5Range809Keys : erdos1011PriceS10A4L5Range809Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L5Range809Domain 809 2 := by decide +kernel

theorem erdos1011PriceS10A4L5Range809Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 4) erdos1011PriceS10A4L5Limit erdos1011PriceS10A4L5Bad erdos1011PriceS10A4L5Range809Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L5Range809 {R J : Nat}
    (hR : 809 ≤ R ∧ R < 811) (hJ : J ∈ erdos1011CapUniverse 10 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L5Range809Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L5Range809Keys erdos1011PriceS10A4L5Range809Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L5Range809
