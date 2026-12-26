import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range629Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range629Table : List Erdos1011PriceWitness := [
  ⟨629, 1, 6, 4, 46⟩,
  ⟨629, 4, 6, 4, 44⟩,
  ⟨629, 5, 6, 4, 70⟩,
  ⟨629, 16, 6, 6, 46⟩,
  ⟨629, 17, 6, 6, 70⟩,
  ⟨629, 20, 6, 6, 70⟩,
  ⟨629, 21, 6, 6, 84⟩,
  ⟨629, 32, 6, 8, 44⟩,
  ⟨629, 33, 6, 8, 70⟩,
  ⟨629, 36, 6, 6, 70⟩,
  ⟨629, 37, 6, 8, 84⟩,
  ⟨629, 64, 6, 6, 46⟩,
  ⟨629, 65, 6, 6, 70⟩,
  ⟨629, 68, 6, 6, 70⟩,
  ⟨629, 69, 6, 6, 82⟩,
  ⟨629, 80, 6, 6, 72⟩,
  ⟨629, 81, 6, 6, 84⟩,
  ⟨629, 84, 6, 6, 86⟩,
  ⟨629, 85, 6, 8, 88⟩,
  ⟨629, 512, 6, 8, 44⟩,
  ⟨629, 513, 6, 8, 70⟩,
  ⟨629, 516, 6, 6, 70⟩,
  ⟨629, 517, 6, 8, 84⟩,
  ⟨629, 528, 6, 8, 70⟩,
  ⟨629, 529, 6, 8, 84⟩,
  ⟨629, 532, 6, 8, 84⟩,
  ⟨629, 533, 6, 8, 88⟩,
  ⟨629, 544, 4, 8, 68⟩,
  ⟨629, 545, 4, 8, 80⟩,
  ⟨629, 548, 4, 8, 80⟩,
  ⟨629, 549, 4, 8, 86⟩,
  ⟨629, 576, 6, 8, 70⟩,
  ⟨629, 577, 4, 8, 84⟩,
  ⟨629, 580, 6, 8, 84⟩,
  ⟨629, 581, 6, 8, 86⟩,
  ⟨629, 592, 4, 8, 84⟩,
  ⟨629, 593, 4, 8, 86⟩,
  ⟨629, 596, 4, 8, 90⟩,
  ⟨629, 597, 6, 8, 84⟩,
  ⟨630, 2, 6, 6, 40⟩,
  ⟨630, 4, 6, 4, 40⟩,
  ⟨630, 16, 6, 4, 40⟩,
  ⟨630, 18, 6, 6, 64⟩,
  ⟨630, 20, 6, 6, 66⟩,
  ⟨630, 32, 6, 6, 40⟩,
  ⟨630, 34, 6, 8, 66⟩,
  ⟨630, 36, 6, 6, 66⟩,
  ⟨630, 64, 6, 6, 40⟩,
  ⟨630, 66, 6, 6, 66⟩,
  ⟨630, 68, 6, 6, 64⟩,
  ⟨630, 80, 6, 6, 64⟩,
  ⟨630, 82, 6, 6, 80⟩,
  ⟨630, 84, 6, 6, 82⟩,
  ⟨630, 512, 6, 6, 40⟩,
  ⟨630, 514, 6, 8, 66⟩,
  ⟨630, 516, 6, 6, 66⟩,
  ⟨630, 528, 6, 6, 66⟩,
  ⟨630, 530, 4, 8, 78⟩,
  ⟨630, 532, 4, 8, 82⟩,
  ⟨630, 544, 4, 8, 62⟩,
  ⟨630, 546, 4, 8, 74⟩,
  ⟨630, 548, 4, 8, 74⟩,
  ⟨630, 576, 6, 8, 66⟩,
  ⟨630, 578, 4, 8, 78⟩,
  ⟨630, 580, 4, 8, 78⟩,
  ⟨630, 592, 4, 8, 78⟩,
  ⟨630, 594, 4, 8, 82⟩,
  ⟨630, 596, 4, 8, 86⟩]

theorem erdos1011PriceS10A5L9Range629Keys : erdos1011PriceS10A5L9Range629Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range629Domain 629 2 := by decide +kernel

theorem erdos1011PriceS10A5L9Range629Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range629Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range629 {R J : Nat}
    (hR : 629 ≤ R ∧ R < 631) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range629Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range629Keys erdos1011PriceS10A5L9Range629Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range629
