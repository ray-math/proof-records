import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range639Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range639Table : List Erdos1011PriceWitness := [
  ⟨639, 1, 4, 4, 48⟩,
  ⟨639, 2, 4, 4, 48⟩,
  ⟨639, 4, 4, 4, 48⟩,
  ⟨639, 5, 4, 6, 74⟩,
  ⟨639, 8, 4, 4, 48⟩,
  ⟨639, 9, 4, 6, 74⟩,
  ⟨639, 10, 4, 6, 74⟩,
  ⟨639, 16, 4, 4, 48⟩,
  ⟨639, 17, 4, 6, 74⟩,
  ⟨639, 18, 4, 6, 74⟩,
  ⟨639, 20, 4, 6, 74⟩,
  ⟨639, 21, 4, 8, 94⟩,
  ⟨639, 32, 4, 4, 48⟩,
  ⟨639, 33, 4, 6, 74⟩,
  ⟨639, 34, 4, 6, 74⟩,
  ⟨639, 36, 4, 6, 74⟩,
  ⟨639, 37, 4, 8, 94⟩,
  ⟨639, 40, 4, 6, 74⟩,
  ⟨639, 41, 4, 8, 94⟩,
  ⟨639, 42, 4, 8, 94⟩,
  ⟨639, 64, 4, 4, 48⟩,
  ⟨639, 66, 4, 6, 74⟩,
  ⟨639, 68, 4, 6, 74⟩,
  ⟨639, 72, 4, 6, 74⟩,
  ⟨639, 74, 4, 8, 94⟩,
  ⟨639, 80, 4, 6, 74⟩,
  ⟨639, 82, 4, 8, 94⟩,
  ⟨639, 84, 4, 8, 94⟩,
  ⟨639, 512, 4, 4, 48⟩,
  ⟨639, 513, 4, 6, 74⟩,
  ⟨639, 514, 4, 6, 74⟩,
  ⟨639, 516, 4, 6, 74⟩,
  ⟨639, 517, 4, 8, 94⟩,
  ⟨639, 520, 4, 6, 74⟩,
  ⟨639, 521, 4, 8, 94⟩,
  ⟨639, 522, 4, 8, 94⟩,
  ⟨639, 528, 4, 6, 74⟩,
  ⟨639, 529, 4, 8, 94⟩,
  ⟨639, 530, 4, 8, 94⟩,
  ⟨639, 532, 4, 8, 94⟩,
  ⟨639, 533, 4, 8, 104⟩,
  ⟨639, 544, 4, 6, 74⟩,
  ⟨639, 545, 4, 8, 94⟩,
  ⟨639, 546, 4, 8, 94⟩,
  ⟨639, 548, 4, 8, 94⟩,
  ⟨639, 549, 4, 8, 104⟩,
  ⟨639, 552, 4, 8, 94⟩,
  ⟨639, 553, 4, 8, 104⟩,
  ⟨639, 554, 4, 8, 104⟩,
  ⟨639, 576, 4, 6, 74⟩,
  ⟨639, 578, 4, 8, 94⟩,
  ⟨639, 580, 4, 8, 94⟩,
  ⟨639, 584, 4, 8, 94⟩,
  ⟨639, 586, 4, 8, 104⟩,
  ⟨639, 592, 4, 8, 94⟩,
  ⟨639, 594, 4, 8, 104⟩,
  ⟨639, 596, 4, 8, 104⟩,
  ⟨640, 128, 8, 8, 16⟩,
  ⟨640, 512, 8, 8, 16⟩,
  ⟨640, 640, 0, 8, 16⟩,
  ⟨641, 1, 8, 8, 24⟩,
  ⟨641, 128, 8, 8, 24⟩,
  ⟨641, 129, 8, 8, 32⟩,
  ⟨641, 512, 8, 8, 24⟩,
  ⟨641, 513, 8, 8, 32⟩,
  ⟨641, 640, 8, 8, 32⟩,
  ⟨641, 641, 0, 8, 24⟩,
  ⟨642, 2, 8, 8, 24⟩,
  ⟨642, 128, 8, 8, 24⟩,
  ⟨642, 130, 8, 8, 32⟩,
  ⟨642, 512, 8, 8, 24⟩,
  ⟨642, 514, 8, 8, 32⟩,
  ⟨642, 640, 8, 8, 32⟩,
  ⟨642, 642, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range639Keys : erdos1011PriceS10A4L7Range639Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range639Domain 639 4 := by decide +kernel

theorem erdos1011PriceS10A4L7Range639Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range639Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range639 {R J : Nat}
    (hR : 639 ≤ R ∧ R < 643) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range639Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range639Keys erdos1011PriceS10A4L7Range639Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range639
