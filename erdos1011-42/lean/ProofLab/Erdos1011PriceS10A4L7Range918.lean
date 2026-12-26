import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range918Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range918Table : List Erdos1011PriceWitness := [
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
  ⟨918, 384, 4, 8, 66⟩,
  ⟨918, 386, 4, 8, 74⟩,
  ⟨918, 388, 4, 8, 76⟩,
  ⟨918, 400, 4, 8, 78⟩,
  ⟨918, 402, 4, 8, 78⟩,
  ⟨918, 404, 4, 8, 80⟩,
  ⟨918, 512, 6, 6, 42⟩,
  ⟨918, 514, 6, 8, 68⟩,
  ⟨918, 516, 6, 6, 68⟩,
  ⟨918, 528, 6, 6, 66⟩,
  ⟨918, 530, 6, 8, 82⟩,
  ⟨918, 532, 6, 8, 82⟩,
  ⟨918, 640, 4, 8, 66⟩,
  ⟨918, 642, 4, 8, 74⟩,
  ⟨918, 644, 4, 8, 76⟩,
  ⟨918, 656, 4, 8, 78⟩,
  ⟨918, 658, 4, 8, 78⟩,
  ⟨918, 660, 4, 8, 80⟩,
  ⟨918, 768, 4, 8, 66⟩,
  ⟨918, 770, 4, 8, 74⟩,
  ⟨918, 772, 4, 8, 76⟩,
  ⟨918, 784, 4, 8, 78⟩,
  ⟨918, 786, 4, 8, 78⟩,
  ⟨918, 788, 4, 8, 80⟩,
  ⟨918, 896, 4, 8, 66⟩,
  ⟨918, 898, 3, 8, 64⟩,
  ⟨918, 900, 3, 8, 67⟩,
  ⟨918, 912, 4, 8, 70⟩]

theorem erdos1011PriceS10A4L7Range918Keys : erdos1011PriceS10A4L7Range918Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range918Domain 918 1 := by decide +kernel

theorem erdos1011PriceS10A4L7Range918Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range918Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range918 {R J : Nat}
    (hR : 918 ≤ R ∧ R < 919) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range918Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range918Keys erdos1011PriceS10A4L7Range918Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range918
