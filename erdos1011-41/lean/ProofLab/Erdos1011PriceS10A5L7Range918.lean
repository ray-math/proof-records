import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range918Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range918Table : List Erdos1011PriceWitness := [
  ⟨918, 2, 6, 6, 42⟩,
  ⟨918, 4, 6, 4, 42⟩,
  ⟨918, 16, 6, 4, 40⟩,
  ⟨918, 18, 6, 6, 66⟩,
  ⟨918, 20, 6, 6, 66⟩,
  ⟨918, 128, 6, 6, 42⟩,
  ⟨918, 130, 6, 8, 68⟩,
  ⟨918, 132, 6, 6, 68⟩,
  ⟨918, 144, 6, 6, 66⟩,
  ⟨918, 146, 6, 8, 82⟩,
  ⟨918, 148, 6, 8, 82⟩,
  ⟨918, 256, 6, 6, 42⟩,
  ⟨918, 258, 6, 8, 68⟩,
  ⟨918, 260, 6, 6, 68⟩,
  ⟨918, 272, 6, 6, 66⟩,
  ⟨918, 274, 6, 8, 82⟩,
  ⟨918, 276, 6, 8, 82⟩,
  ⟨918, 384, 4, 8, 68⟩,
  ⟨918, 386, 4, 8, 80⟩,
  ⟨918, 388, 4, 8, 80⟩,
  ⟨918, 400, 4, 8, 80⟩,
  ⟨918, 402, 4, 8, 86⟩,
  ⟨918, 404, 4, 8, 88⟩,
  ⟨918, 512, 6, 6, 42⟩,
  ⟨918, 514, 6, 8, 68⟩,
  ⟨918, 516, 6, 6, 68⟩,
  ⟨918, 528, 6, 6, 66⟩,
  ⟨918, 530, 6, 8, 82⟩,
  ⟨918, 532, 6, 8, 82⟩,
  ⟨918, 640, 4, 8, 68⟩,
  ⟨918, 642, 4, 8, 80⟩,
  ⟨918, 644, 4, 8, 80⟩,
  ⟨918, 656, 4, 8, 80⟩,
  ⟨918, 658, 4, 8, 86⟩,
  ⟨918, 660, 4, 8, 88⟩,
  ⟨918, 768, 4, 8, 68⟩,
  ⟨918, 770, 4, 8, 80⟩,
  ⟨918, 772, 4, 8, 80⟩,
  ⟨918, 784, 4, 8, 80⟩,
  ⟨918, 786, 4, 8, 86⟩,
  ⟨918, 788, 4, 8, 88⟩,
  ⟨918, 896, 4, 10, 72⟩,
  ⟨918, 898, 3, 10, 72⟩,
  ⟨918, 900, 3, 10, 75⟩,
  ⟨918, 912, 4, 10, 78⟩,
  ⟨918, 914, 0, 10, 70⟩,
  ⟨918, 916, 2, 10, 74⟩]

theorem erdos1011PriceS10A5L7Range918Keys : erdos1011PriceS10A5L7Range918Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range918Domain 918 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range918Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range918Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range918 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range918Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range918Keys erdos1011PriceS10A5L7Range918Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range918
