import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range637Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range637Table : List Erdos1011PriceWitness := [
  ⟨637, 1, 6, 2, 40⟩,
  ⟨637, 4, 6, 4, 40⟩,
  ⟨637, 5, 4, 4, 68⟩,
  ⟨637, 8, 6, 6, 42⟩,
  ⟨637, 9, 4, 6, 66⟩,
  ⟨637, 16, 6, 6, 42⟩,
  ⟨637, 17, 4, 6, 66⟩,
  ⟨637, 20, 4, 6, 66⟩,
  ⟨637, 21, 4, 6, 82⟩,
  ⟨637, 32, 6, 6, 42⟩,
  ⟨637, 33, 4, 6, 66⟩,
  ⟨637, 36, 4, 6, 66⟩,
  ⟨637, 37, 4, 6, 82⟩,
  ⟨637, 40, 4, 6, 66⟩,
  ⟨637, 41, 4, 6, 82⟩,
  ⟨637, 64, 6, 4, 42⟩,
  ⟨637, 65, 4, 4, 66⟩,
  ⟨637, 68, 4, 4, 68⟩,
  ⟨637, 69, 4, 6, 82⟩,
  ⟨637, 72, 4, 6, 66⟩,
  ⟨637, 73, 4, 6, 80⟩,
  ⟨637, 80, 4, 6, 66⟩,
  ⟨637, 81, 4, 6, 80⟩,
  ⟨637, 84, 4, 6, 82⟩,
  ⟨637, 85, 4, 6, 92⟩,
  ⟨637, 512, 6, 6, 42⟩,
  ⟨637, 513, 4, 6, 66⟩,
  ⟨637, 516, 4, 6, 66⟩,
  ⟨637, 517, 4, 6, 82⟩,
  ⟨637, 520, 4, 6, 66⟩,
  ⟨637, 521, 4, 6, 82⟩,
  ⟨637, 528, 4, 6, 66⟩,
  ⟨637, 529, 4, 6, 82⟩,
  ⟨637, 532, 4, 8, 82⟩,
  ⟨637, 533, 4, 8, 92⟩,
  ⟨637, 544, 4, 6, 66⟩,
  ⟨637, 545, 4, 6, 82⟩,
  ⟨637, 548, 4, 8, 82⟩,
  ⟨637, 549, 4, 8, 92⟩,
  ⟨637, 552, 4, 8, 82⟩,
  ⟨637, 553, 3, 8, 92⟩,
  ⟨637, 576, 4, 6, 66⟩,
  ⟨637, 577, 4, 6, 80⟩,
  ⟨637, 580, 4, 6, 82⟩,
  ⟨637, 581, 4, 6, 92⟩,
  ⟨637, 584, 4, 8, 82⟩,
  ⟨637, 585, 3, 8, 90⟩,
  ⟨637, 592, 4, 8, 82⟩,
  ⟨637, 593, 4, 8, 90⟩,
  ⟨637, 596, 4, 8, 92⟩,
  ⟨637, 597, 4, 8, 96⟩]

theorem erdos1011PriceS10A5L9Range637Keys : erdos1011PriceS10A5L9Range637Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range637Domain 637 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range637Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range637Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range637 {R J : Nat}
    (hR : 637 ≤ R ∧ R < 638) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range637Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range637Keys erdos1011PriceS10A5L9Range637Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range637
