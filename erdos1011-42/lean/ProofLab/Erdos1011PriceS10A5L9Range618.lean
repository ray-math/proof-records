import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range618Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range618Table : List Erdos1011PriceWitness := [
  ⟨618, 2, 8, 6, 40⟩,
  ⟨618, 8, 8, 4, 40⟩,
  ⟨618, 10, 8, 6, 62⟩,
  ⟨618, 32, 8, 6, 42⟩,
  ⟨618, 34, 8, 6, 64⟩,
  ⟨618, 40, 8, 6, 66⟩,
  ⟨618, 42, 8, 8, 74⟩,
  ⟨618, 64, 8, 8, 42⟩,
  ⟨618, 66, 8, 8, 66⟩,
  ⟨618, 72, 8, 6, 66⟩,
  ⟨618, 74, 8, 8, 74⟩,
  ⟨618, 512, 6, 8, 40⟩,
  ⟨618, 514, 6, 8, 60⟩,
  ⟨618, 520, 6, 8, 60⟩,
  ⟨618, 522, 6, 8, 68⟩,
  ⟨618, 544, 6, 8, 60⟩,
  ⟨618, 546, 6, 8, 68⟩,
  ⟨618, 552, 6, 8, 70⟩,
  ⟨618, 554, 6, 10, 68⟩,
  ⟨618, 576, 6, 10, 58⟩,
  ⟨618, 578, 4, 10, 68⟩,
  ⟨618, 584, 6, 8, 68⟩,
  ⟨618, 586, 6, 10, 66⟩,
  ⟨619, 1, 6, 6, 44⟩,
  ⟨619, 2, 6, 6, 44⟩,
  ⟨619, 8, 6, 4, 42⟩,
  ⟨619, 9, 6, 6, 68⟩,
  ⟨619, 10, 6, 6, 68⟩,
  ⟨619, 32, 6, 6, 44⟩,
  ⟨619, 33, 6, 6, 70⟩,
  ⟨619, 34, 6, 6, 68⟩,
  ⟨619, 40, 6, 6, 68⟩,
  ⟨619, 41, 6, 6, 84⟩,
  ⟨619, 42, 6, 6, 84⟩,
  ⟨619, 64, 6, 6, 44⟩,
  ⟨619, 65, 6, 8, 68⟩,
  ⟨619, 66, 6, 6, 70⟩,
  ⟨619, 72, 6, 6, 68⟩,
  ⟨619, 73, 6, 6, 82⟩,
  ⟨619, 74, 6, 6, 84⟩,
  ⟨619, 512, 6, 8, 42⟩,
  ⟨619, 513, 4, 8, 68⟩,
  ⟨619, 514, 6, 8, 68⟩,
  ⟨619, 520, 6, 6, 68⟩,
  ⟨619, 521, 4, 8, 80⟩,
  ⟨619, 522, 6, 8, 82⟩,
  ⟨619, 544, 6, 8, 68⟩,
  ⟨619, 545, 4, 8, 78⟩,
  ⟨619, 546, 4, 8, 80⟩,
  ⟨619, 552, 6, 8, 82⟩,
  ⟨619, 553, 4, 8, 84⟩,
  ⟨619, 554, 4, 8, 88⟩,
  ⟨619, 576, 4, 8, 68⟩,
  ⟨619, 577, 4, 8, 74⟩,
  ⟨619, 578, 4, 8, 78⟩,
  ⟨619, 584, 4, 8, 80⟩,
  ⟨619, 585, 4, 8, 78⟩,
  ⟨619, 586, 4, 8, 84⟩,
  ⟨620, 4, 6, 6, 40⟩,
  ⟨620, 8, 8, 6, 38⟩,
  ⟨620, 32, 8, 6, 38⟩,
  ⟨620, 36, 6, 6, 60⟩,
  ⟨620, 40, 6, 8, 62⟩,
  ⟨620, 64, 6, 6, 40⟩,
  ⟨620, 68, 6, 8, 58⟩,
  ⟨620, 72, 6, 6, 60⟩,
  ⟨620, 512, 6, 8, 36⟩,
  ⟨620, 516, 6, 8, 56⟩,
  ⟨620, 520, 6, 8, 56⟩,
  ⟨620, 544, 6, 8, 56⟩,
  ⟨620, 548, 6, 8, 66⟩,
  ⟨620, 552, 6, 8, 70⟩,
  ⟨620, 576, 6, 8, 56⟩,
  ⟨620, 580, 4, 10, 66⟩,
  ⟨620, 584, 6, 8, 66⟩]

theorem erdos1011PriceS10A5L9Range618Keys : erdos1011PriceS10A5L9Range618Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range618Domain 618 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range618Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range618Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range618 {R J : Nat}
    (hR : 618 ≤ R ∧ R < 621) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range618Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range618Keys erdos1011PriceS10A5L9Range618Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range618
