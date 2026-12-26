import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range840Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range840Table : List Erdos1011PriceWitness := [
  ⟨840, 8, 8, 8, 32⟩,
  ⟨840, 64, 8, 8, 32⟩,
  ⟨840, 72, 8, 8, 48⟩,
  ⟨840, 256, 8, 8, 32⟩,
  ⟨840, 264, 8, 8, 48⟩,
  ⟨840, 320, 8, 8, 48⟩,
  ⟨840, 328, 8, 8, 48⟩,
  ⟨840, 512, 8, 8, 32⟩,
  ⟨840, 520, 8, 8, 48⟩,
  ⟨840, 576, 8, 8, 48⟩,
  ⟨840, 584, 8, 8, 48⟩,
  ⟨840, 768, 6, 8, 48⟩,
  ⟨840, 776, 6, 8, 46⟩,
  ⟨840, 832, 6, 8, 46⟩,
  ⟨840, 840, 0, 8, 32⟩,
  ⟨841, 1, 8, 8, 40⟩,
  ⟨841, 8, 8, 6, 40⟩,
  ⟨841, 9, 8, 8, 64⟩,
  ⟨841, 64, 8, 8, 40⟩,
  ⟨841, 72, 8, 8, 64⟩,
  ⟨841, 256, 8, 8, 40⟩,
  ⟨841, 257, 8, 8, 64⟩,
  ⟨841, 264, 8, 8, 64⟩,
  ⟨841, 265, 6, 8, 72⟩,
  ⟨841, 320, 8, 8, 64⟩,
  ⟨841, 328, 6, 8, 72⟩,
  ⟨841, 512, 8, 8, 40⟩,
  ⟨841, 513, 8, 8, 64⟩,
  ⟨841, 520, 8, 8, 64⟩,
  ⟨841, 521, 6, 8, 72⟩,
  ⟨841, 576, 8, 8, 64⟩,
  ⟨841, 584, 6, 8, 72⟩,
  ⟨841, 768, 6, 8, 62⟩,
  ⟨841, 769, 6, 8, 66⟩,
  ⟨841, 776, 6, 8, 68⟩,
  ⟨841, 777, 6, 8, 60⟩,
  ⟨841, 832, 6, 8, 66⟩,
  ⟨841, 840, 6, 8, 60⟩,
  ⟨842, 2, 8, 6, 38⟩,
  ⟨842, 8, 8, 6, 40⟩,
  ⟨842, 10, 8, 6, 64⟩,
  ⟨842, 64, 8, 6, 40⟩,
  ⟨842, 66, 8, 6, 64⟩,
  ⟨842, 72, 8, 6, 64⟩,
  ⟨842, 74, 8, 8, 72⟩,
  ⟨842, 256, 8, 8, 40⟩,
  ⟨842, 258, 8, 8, 64⟩,
  ⟨842, 264, 8, 8, 64⟩,
  ⟨842, 266, 8, 8, 72⟩,
  ⟨842, 320, 8, 8, 64⟩,
  ⟨842, 322, 8, 8, 72⟩,
  ⟨842, 328, 8, 8, 72⟩,
  ⟨842, 330, 8, 8, 64⟩,
  ⟨842, 512, 8, 8, 40⟩,
  ⟨842, 514, 8, 8, 64⟩,
  ⟨842, 520, 8, 8, 64⟩,
  ⟨842, 522, 8, 8, 72⟩,
  ⟨842, 576, 8, 8, 64⟩,
  ⟨842, 578, 8, 8, 72⟩,
  ⟨842, 584, 8, 8, 72⟩,
  ⟨842, 586, 8, 8, 64⟩,
  ⟨842, 768, 6, 8, 56⟩,
  ⟨842, 770, 6, 8, 64⟩,
  ⟨842, 776, 4, 8, 62⟩,
  ⟨842, 778, 4, 8, 58⟩,
  ⟨842, 832, 4, 8, 62⟩,
  ⟨842, 834, 4, 8, 58⟩,
  ⟨842, 840, 4, 8, 52⟩]

theorem erdos1011PriceS10A4L7Range840Keys : erdos1011PriceS10A4L7Range840Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range840Domain 840 3 := by decide +kernel

theorem erdos1011PriceS10A4L7Range840Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range840Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range840 {R J : Nat}
    (hR : 840 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range840Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range840Keys erdos1011PriceS10A4L7Range840Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range840
