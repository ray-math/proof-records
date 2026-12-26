import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range840Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range840Table : List Erdos1011PriceWitness := [
  ⟨840, 8, 8, 8, 36⟩,
  ⟨840, 64, 8, 6, 36⟩,
  ⟨840, 72, 8, 8, 52⟩,
  ⟨840, 256, 8, 6, 34⟩,
  ⟨840, 264, 8, 8, 52⟩,
  ⟨840, 320, 8, 8, 52⟩,
  ⟨840, 328, 8, 8, 52⟩,
  ⟨840, 512, 6, 10, 34⟩,
  ⟨840, 520, 6, 10, 46⟩,
  ⟨840, 576, 6, 10, 48⟩,
  ⟨840, 584, 6, 10, 48⟩,
  ⟨840, 768, 6, 8, 50⟩,
  ⟨840, 776, 6, 10, 50⟩,
  ⟨840, 832, 6, 10, 52⟩,
  ⟨840, 840, 0, 10, 40⟩,
  ⟨841, 1, 8, 8, 40⟩,
  ⟨841, 8, 8, 6, 40⟩,
  ⟨841, 9, 6, 8, 60⟩,
  ⟨841, 64, 8, 6, 38⟩,
  ⟨841, 65, 6, 8, 62⟩,
  ⟨841, 72, 6, 6, 62⟩,
  ⟨841, 73, 6, 8, 68⟩,
  ⟨841, 256, 8, 6, 38⟩,
  ⟨841, 264, 6, 6, 64⟩,
  ⟨841, 320, 8, 6, 64⟩,
  ⟨841, 328, 6, 8, 72⟩,
  ⟨841, 512, 6, 8, 38⟩,
  ⟨841, 513, 6, 8, 58⟩,
  ⟨841, 520, 6, 8, 58⟩,
  ⟨841, 521, 4, 10, 66⟩,
  ⟨841, 576, 6, 8, 58⟩,
  ⟨841, 577, 6, 8, 68⟩,
  ⟨841, 584, 6, 8, 66⟩,
  ⟨841, 585, 4, 10, 64⟩,
  ⟨841, 768, 6, 8, 58⟩,
  ⟨841, 776, 6, 8, 68⟩,
  ⟨841, 832, 6, 8, 70⟩,
  ⟨841, 840, 6, 10, 68⟩,
  ⟨842, 2, 8, 6, 42⟩,
  ⟨842, 8, 8, 6, 44⟩,
  ⟨842, 10, 8, 6, 68⟩,
  ⟨842, 64, 8, 6, 44⟩,
  ⟨842, 66, 8, 6, 66⟩,
  ⟨842, 72, 8, 6, 68⟩,
  ⟨842, 74, 8, 6, 76⟩,
  ⟨842, 256, 8, 6, 42⟩,
  ⟨842, 258, 8, 6, 64⟩,
  ⟨842, 264, 8, 6, 66⟩,
  ⟨842, 266, 8, 6, 76⟩,
  ⟨842, 320, 8, 6, 68⟩,
  ⟨842, 322, 8, 6, 76⟩,
  ⟨842, 328, 8, 6, 76⟩,
  ⟨842, 330, 8, 8, 68⟩,
  ⟨842, 512, 6, 10, 38⟩,
  ⟨842, 514, 6, 8, 60⟩,
  ⟨842, 520, 6, 10, 58⟩,
  ⟨842, 522, 4, 10, 68⟩,
  ⟨842, 576, 6, 10, 58⟩,
  ⟨842, 578, 4, 8, 68⟩,
  ⟨842, 584, 4, 10, 62⟩,
  ⟨842, 586, 4, 10, 60⟩,
  ⟨842, 768, 6, 8, 60⟩,
  ⟨842, 770, 6, 8, 68⟩,
  ⟨842, 776, 4, 8, 68⟩,
  ⟨842, 778, 4, 10, 66⟩,
  ⟨842, 832, 4, 10, 68⟩,
  ⟨842, 834, 4, 10, 66⟩,
  ⟨842, 840, 4, 10, 60⟩,
  ⟨842, 842, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L9Range840Keys : erdos1011PriceS10A5L9Range840Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range840Domain 840 3 := by decide +kernel

theorem erdos1011PriceS10A5L9Range840Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range840Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range840 {R J : Nat}
    (hR : 840 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range840Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range840Keys erdos1011PriceS10A5L9Range840Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range840
