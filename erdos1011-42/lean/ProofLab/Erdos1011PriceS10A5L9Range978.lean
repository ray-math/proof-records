import ProofLab.Erdos1011PriceS10A5L9Base

def erdos1011PriceS10A5L9Range978Domain : List Nat := (erdos1011CapUniverse 10 9 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L9Range978Table : List Erdos1011PriceWitness := [
  ⟨978, 2, 6, 4, 44⟩,
  ⟨978, 16, 6, 4, 44⟩,
  ⟨978, 18, 6, 4, 68⟩,
  ⟨978, 64, 6, 6, 44⟩,
  ⟨978, 66, 6, 6, 68⟩,
  ⟨978, 80, 6, 6, 70⟩,
  ⟨978, 82, 6, 6, 82⟩,
  ⟨978, 128, 6, 8, 42⟩,
  ⟨978, 130, 6, 8, 68⟩,
  ⟨978, 144, 6, 8, 68⟩,
  ⟨978, 146, 6, 8, 82⟩,
  ⟨978, 256, 6, 6, 44⟩,
  ⟨978, 258, 6, 6, 70⟩,
  ⟨978, 272, 6, 6, 68⟩,
  ⟨978, 274, 6, 6, 82⟩,
  ⟨978, 320, 6, 6, 68⟩,
  ⟨978, 322, 6, 6, 84⟩,
  ⟨978, 336, 6, 6, 84⟩,
  ⟨978, 338, 6, 8, 88⟩,
  ⟨978, 512, 6, 8, 42⟩,
  ⟨978, 514, 6, 8, 68⟩,
  ⟨978, 528, 6, 8, 68⟩,
  ⟨978, 530, 6, 8, 82⟩,
  ⟨978, 576, 6, 8, 68⟩,
  ⟨978, 578, 6, 8, 82⟩,
  ⟨978, 592, 6, 8, 84⟩,
  ⟨978, 594, 6, 8, 86⟩,
  ⟨978, 640, 4, 8, 64⟩,
  ⟨978, 642, 4, 8, 76⟩,
  ⟨978, 656, 4, 8, 76⟩,
  ⟨978, 658, 4, 8, 80⟩,
  ⟨978, 768, 6, 8, 68⟩,
  ⟨978, 770, 6, 8, 84⟩,
  ⟨978, 784, 6, 8, 82⟩,
  ⟨978, 786, 6, 8, 86⟩,
  ⟨978, 832, 4, 8, 82⟩,
  ⟨978, 834, 4, 8, 88⟩,
  ⟨978, 848, 4, 8, 88⟩,
  ⟨978, 850, 6, 8, 84⟩]

theorem erdos1011PriceS10A5L9Range978Keys : erdos1011PriceS10A5L9Range978Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L9Range978Domain 978 1 := by decide +kernel

theorem erdos1011PriceS10A5L9Range978Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 9 5) erdos1011PriceS10A5L9Limit erdos1011PriceS10A5L9Bad erdos1011PriceS10A5L9Range978Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L9Range978 {R J : Nat}
    (hR : 978 ≤ R ∧ R < 979) (hJ : J ∈ erdos1011CapUniverse 10 9 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 9 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L9Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L9Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L9Range978Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L9Range978Keys erdos1011PriceS10A5L9Range978Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L9Range978
