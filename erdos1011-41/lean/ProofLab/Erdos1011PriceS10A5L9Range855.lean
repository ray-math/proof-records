import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range855Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range855Table : List Erdos1011PriceWitness := [
  ⟨855, 1, 6, 6, 48⟩,
  ⟨855, 2, 6, 6, 48⟩,
  ⟨855, 4, 6, 4, 48⟩,
  ⟨855, 5, 5, 6, 79⟩,
  ⟨855, 16, 6, 2, 46⟩,
  ⟨855, 17, 5, 6, 78⟩,
  ⟨855, 18, 5, 6, 78⟩,
  ⟨855, 20, 6, 4, 78⟩,
  ⟨855, 21, 4, 6, 96⟩,
  ⟨855, 64, 6, 2, 46⟩,
  ⟨855, 65, 5, 6, 78⟩,
  ⟨855, 66, 5, 6, 78⟩,
  ⟨855, 68, 6, 4, 76⟩,
  ⟨855, 69, 4, 6, 94⟩,
  ⟨855, 80, 6, 4, 74⟩,
  ⟨855, 81, 4, 6, 94⟩,
  ⟨855, 82, 4, 6, 94⟩,
  ⟨855, 84, 6, 4, 96⟩,
  ⟨855, 85, 4, 6, 104⟩,
  ⟨855, 256, 6, 4, 48⟩,
  ⟨855, 258, 5, 6, 79⟩,
  ⟨855, 260, 6, 6, 78⟩,
  ⟨855, 272, 6, 4, 76⟩,
  ⟨855, 274, 4, 6, 94⟩,
  ⟨855, 276, 5, 6, 96⟩,
  ⟨855, 320, 6, 4, 78⟩,
  ⟨855, 322, 4, 6, 96⟩,
  ⟨855, 324, 5, 6, 96⟩,
  ⟨855, 336, 6, 4, 96⟩,
  ⟨855, 338, 4, 6, 104⟩,
  ⟨855, 340, 5, 6, 104⟩,
  ⟨855, 512, 6, 6, 48⟩,
  ⟨855, 513, 4, 8, 72⟩,
  ⟨855, 514, 4, 8, 72⟩,
  ⟨855, 516, 4, 6, 78⟩,
  ⟨855, 517, 4, 8, 88⟩,
  ⟨855, 528, 4, 6, 78⟩,
  ⟨855, 529, 4, 8, 88⟩,
  ⟨855, 530, 4, 8, 88⟩,
  ⟨855, 532, 4, 6, 94⟩,
  ⟨855, 533, 4, 8, 98⟩,
  ⟨855, 576, 4, 6, 78⟩,
  ⟨855, 577, 4, 8, 88⟩,
  ⟨855, 578, 4, 8, 88⟩,
  ⟨855, 580, 4, 6, 92⟩,
  ⟨855, 581, 4, 8, 96⟩,
  ⟨855, 592, 4, 6, 92⟩,
  ⟨855, 593, 4, 8, 96⟩,
  ⟨855, 594, 4, 8, 96⟩,
  ⟨855, 596, 4, 6, 102⟩,
  ⟨855, 597, 4, 8, 100⟩,
  ⟨855, 768, 4, 6, 78⟩,
  ⟨855, 770, 4, 8, 88⟩,
  ⟨855, 772, 4, 8, 92⟩,
  ⟨855, 784, 4, 6, 92⟩,
  ⟨855, 786, 4, 8, 96⟩,
  ⟨855, 788, 4, 8, 100⟩,
  ⟨855, 832, 4, 6, 94⟩,
  ⟨855, 834, 4, 8, 98⟩,
  ⟨855, 836, 4, 8, 100⟩,
  ⟨855, 848, 4, 6, 102⟩,
  ⟨855, 850, 4, 8, 100⟩,
  ⟨855, 852, 4, 8, 102⟩]

theorem erdos1011PriceS10A5L9Range855Keys : erdos1011PriceS10A5L9Range855Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range855Domain 855 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range855Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range855Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range855 {R J : Nat}
    (hR : 855 ≤ R ∧ R < 856) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range855Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range855Keys erdos1011PriceS10A5L9Range855Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range855
