import ProofLab.Erdos1011PriceS10A4L9Base

def erdos1011PriceS10A4L9Range807Domain : List Nat := (erdos1011CapUniverse 10 9 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L9Range807Table : List Erdos1011PriceWitness := [
  ⟨807, 1, 6, 6, 36⟩,
  ⟨807, 2, 6, 6, 36⟩,
  ⟨807, 4, 6, 6, 36⟩,
  ⟨807, 5, 6, 6, 64⟩,
  ⟨807, 32, 6, 4, 36⟩,
  ⟨807, 33, 6, 6, 62⟩,
  ⟨807, 34, 6, 6, 62⟩,
  ⟨807, 36, 6, 6, 60⟩,
  ⟨807, 37, 6, 8, 78⟩,
  ⟨807, 256, 6, 6, 36⟩,
  ⟨807, 258, 6, 6, 64⟩,
  ⟨807, 260, 6, 6, 62⟩,
  ⟨807, 288, 6, 6, 60⟩,
  ⟨807, 290, 6, 8, 78⟩,
  ⟨807, 292, 6, 6, 74⟩,
  ⟨807, 512, 6, 6, 36⟩,
  ⟨807, 513, 6, 8, 64⟩,
  ⟨807, 514, 6, 8, 64⟩,
  ⟨807, 516, 6, 6, 64⟩,
  ⟨807, 517, 4, 8, 74⟩,
  ⟨807, 544, 6, 6, 62⟩,
  ⟨807, 545, 4, 8, 76⟩,
  ⟨807, 546, 4, 8, 76⟩,
  ⟨807, 548, 6, 8, 78⟩,
  ⟨807, 549, 4, 8, 76⟩,
  ⟨807, 768, 6, 6, 64⟩,
  ⟨807, 770, 4, 8, 74⟩,
  ⟨807, 772, 4, 8, 78⟩,
  ⟨807, 800, 6, 8, 78⟩,
  ⟨807, 802, 4, 8, 76⟩,
  ⟨807, 804, 4, 8, 80⟩,
  ⟨808, 8, 8, 6, 30⟩,
  ⟨808, 32, 8, 6, 32⟩,
  ⟨808, 40, 8, 8, 48⟩,
  ⟨808, 256, 8, 8, 32⟩,
  ⟨808, 264, 8, 8, 48⟩,
  ⟨808, 288, 8, 8, 48⟩,
  ⟨808, 296, 8, 8, 48⟩,
  ⟨808, 512, 6, 8, 32⟩,
  ⟨808, 520, 6, 8, 46⟩,
  ⟨808, 544, 6, 8, 44⟩,
  ⟨808, 552, 6, 8, 46⟩,
  ⟨808, 768, 6, 8, 42⟩,
  ⟨808, 776, 6, 8, 44⟩,
  ⟨808, 800, 6, 8, 42⟩,
  ⟨808, 808, 0, 8, 32⟩,
  ⟨809, 1, 8, 8, 40⟩,
  ⟨809, 8, 8, 6, 38⟩,
  ⟨809, 9, 6, 6, 64⟩,
  ⟨809, 32, 8, 6, 38⟩,
  ⟨809, 33, 6, 8, 64⟩,
  ⟨809, 40, 8, 6, 62⟩,
  ⟨809, 41, 6, 8, 72⟩,
  ⟨809, 256, 8, 8, 40⟩,
  ⟨809, 264, 6, 8, 64⟩,
  ⟨809, 288, 6, 6, 64⟩,
  ⟨809, 296, 6, 8, 72⟩,
  ⟨809, 512, 6, 8, 40⟩,
  ⟨809, 513, 6, 8, 56⟩,
  ⟨809, 520, 6, 8, 60⟩,
  ⟨809, 521, 6, 8, 64⟩,
  ⟨809, 544, 6, 8, 60⟩,
  ⟨809, 545, 6, 8, 64⟩,
  ⟨809, 552, 6, 8, 68⟩,
  ⟨809, 553, 6, 8, 60⟩,
  ⟨809, 768, 6, 8, 56⟩,
  ⟨809, 776, 6, 8, 64⟩,
  ⟨809, 800, 6, 8, 64⟩,
  ⟨809, 808, 6, 8, 60⟩]

theorem erdos1011PriceS10A4L9Range807Keys : erdos1011PriceS10A4L9Range807Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L9Range807Domain 807 3 := by decide +kernel

theorem erdos1011PriceS10A4L9Range807Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 4) erdos1011PriceS10A4L9Limit erdos1011PriceS10A4L9Bad erdos1011PriceS10A4L9Range807Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L9Range807 {R J : Nat}
    (hR : 807 ≤ R ∧ R < 810) (hJ : J ∈ erdos1011CapUniverse 10 9 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L9Range807Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L9Range807Keys erdos1011PriceS10A4L9Range807Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L9Range807
