import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range840Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range840Table : List Erdos1011PriceWitness := [
  ⟨840, 8, 10, 8, 38⟩,
  ⟨840, 64, 10, 8, 38⟩,
  ⟨840, 72, 8, 8, 56⟩,
  ⟨840, 256, 8, 10, 38⟩,
  ⟨840, 264, 8, 10, 56⟩,
  ⟨840, 320, 8, 10, 56⟩,
  ⟨840, 328, 8, 10, 58⟩,
  ⟨840, 512, 8, 10, 38⟩,
  ⟨840, 520, 8, 10, 56⟩,
  ⟨840, 576, 8, 10, 56⟩,
  ⟨840, 584, 8, 10, 58⟩,
  ⟨840, 768, 6, 10, 52⟩,
  ⟨840, 776, 6, 10, 52⟩,
  ⟨840, 832, 6, 10, 52⟩,
  ⟨840, 840, 0, 10, 40⟩,
  ⟨841, 1, 8, 8, 40⟩,
  ⟨841, 8, 8, 6, 40⟩,
  ⟨841, 9, 8, 8, 64⟩,
  ⟨841, 64, 8, 8, 40⟩,
  ⟨841, 72, 8, 8, 64⟩,
  ⟨841, 256, 8, 8, 40⟩,
  ⟨841, 257, 8, 8, 68⟩,
  ⟨841, 264, 8, 8, 66⟩,
  ⟨841, 265, 6, 10, 78⟩,
  ⟨841, 320, 8, 8, 68⟩,
  ⟨841, 328, 6, 10, 78⟩,
  ⟨841, 512, 8, 8, 40⟩,
  ⟨841, 513, 8, 8, 68⟩,
  ⟨841, 520, 8, 8, 66⟩,
  ⟨841, 521, 6, 10, 78⟩,
  ⟨841, 576, 8, 8, 68⟩,
  ⟨841, 584, 6, 10, 78⟩,
  ⟨841, 768, 6, 10, 66⟩,
  ⟨841, 769, 6, 10, 72⟩,
  ⟨841, 776, 6, 10, 74⟩,
  ⟨841, 777, 6, 10, 68⟩,
  ⟨841, 832, 6, 10, 72⟩,
  ⟨841, 840, 6, 10, 68⟩,
  ⟨842, 2, 8, 6, 46⟩,
  ⟨842, 8, 8, 6, 48⟩,
  ⟨842, 10, 8, 6, 72⟩,
  ⟨842, 64, 8, 6, 48⟩,
  ⟨842, 66, 8, 6, 72⟩,
  ⟨842, 72, 8, 6, 72⟩,
  ⟨842, 74, 8, 8, 80⟩,
  ⟨842, 256, 8, 10, 46⟩,
  ⟨842, 258, 8, 8, 72⟩,
  ⟨842, 264, 8, 10, 72⟩,
  ⟨842, 266, 8, 10, 82⟩,
  ⟨842, 320, 8, 10, 72⟩,
  ⟨842, 322, 8, 10, 82⟩,
  ⟨842, 328, 8, 10, 82⟩,
  ⟨842, 330, 8, 10, 76⟩,
  ⟨842, 512, 8, 10, 46⟩,
  ⟨842, 514, 8, 8, 72⟩,
  ⟨842, 520, 8, 10, 72⟩,
  ⟨842, 522, 8, 10, 82⟩,
  ⟨842, 576, 8, 10, 72⟩,
  ⟨842, 578, 8, 10, 82⟩,
  ⟨842, 584, 8, 10, 82⟩,
  ⟨842, 586, 8, 10, 76⟩,
  ⟨842, 768, 6, 10, 60⟩,
  ⟨842, 770, 6, 10, 70⟩,
  ⟨842, 776, 4, 10, 68⟩,
  ⟨842, 778, 4, 10, 66⟩,
  ⟨842, 832, 4, 10, 68⟩,
  ⟨842, 834, 4, 10, 66⟩,
  ⟨842, 840, 4, 10, 60⟩,
  ⟨842, 842, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L7Range840Keys : erdos1011PriceS10A5L7Range840Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range840Domain 840 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range840Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range840Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range840 {R J : Nat}
    (hR : 840 ≤ R ∧ R < 843) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range840Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range840Keys erdos1011PriceS10A5L7Range840Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range840
