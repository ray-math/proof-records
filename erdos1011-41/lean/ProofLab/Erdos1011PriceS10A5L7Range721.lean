import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range721Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range721Table : List Erdos1011PriceWitness := [
  ⟨721, 1, 8, 8, 44⟩,
  ⟨721, 16, 8, 6, 42⟩,
  ⟨721, 17, 8, 8, 68⟩,
  ⟨721, 64, 8, 6, 44⟩,
  ⟨721, 80, 8, 8, 68⟩,
  ⟨721, 128, 8, 8, 44⟩,
  ⟨721, 129, 8, 10, 70⟩,
  ⟨721, 144, 8, 8, 68⟩,
  ⟨721, 145, 8, 10, 80⟩,
  ⟨721, 192, 8, 8, 70⟩,
  ⟨721, 208, 8, 10, 80⟩,
  ⟨721, 512, 8, 8, 44⟩,
  ⟨721, 513, 8, 10, 70⟩,
  ⟨721, 528, 8, 8, 68⟩,
  ⟨721, 529, 8, 10, 80⟩,
  ⟨721, 576, 8, 8, 70⟩,
  ⟨721, 592, 8, 10, 80⟩,
  ⟨721, 640, 6, 10, 62⟩,
  ⟨721, 641, 6, 10, 68⟩,
  ⟨721, 656, 6, 10, 72⟩,
  ⟨721, 657, 6, 10, 66⟩,
  ⟨721, 704, 6, 10, 70⟩,
  ⟨721, 720, 6, 10, 68⟩,
  ⟨722, 2, 8, 6, 48⟩,
  ⟨722, 16, 8, 6, 48⟩,
  ⟨722, 18, 8, 6, 72⟩,
  ⟨722, 64, 8, 6, 46⟩,
  ⟨722, 66, 8, 6, 72⟩,
  ⟨722, 80, 8, 6, 72⟩,
  ⟨722, 82, 8, 8, 80⟩,
  ⟨722, 128, 8, 10, 46⟩,
  ⟨722, 130, 8, 10, 72⟩,
  ⟨722, 144, 8, 10, 72⟩,
  ⟨722, 146, 8, 10, 82⟩,
  ⟨722, 192, 8, 8, 72⟩,
  ⟨722, 194, 8, 10, 82⟩,
  ⟨722, 208, 8, 10, 82⟩,
  ⟨722, 210, 8, 10, 76⟩,
  ⟨722, 512, 8, 10, 46⟩,
  ⟨722, 514, 8, 10, 72⟩,
  ⟨722, 528, 8, 10, 72⟩,
  ⟨722, 530, 8, 10, 82⟩,
  ⟨722, 576, 8, 8, 72⟩,
  ⟨722, 578, 8, 10, 82⟩,
  ⟨722, 592, 8, 10, 82⟩,
  ⟨722, 594, 8, 10, 76⟩,
  ⟨722, 640, 6, 10, 60⟩,
  ⟨722, 642, 4, 10, 68⟩,
  ⟨722, 656, 4, 10, 68⟩,
  ⟨722, 658, 4, 10, 60⟩,
  ⟨722, 704, 6, 10, 70⟩,
  ⟨722, 706, 4, 10, 66⟩,
  ⟨722, 720, 4, 10, 66⟩,
  ⟨722, 722, 0, 10, 50⟩]

theorem erdos1011PriceS10A5L7Range721Keys : erdos1011PriceS10A5L7Range721Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range721Domain 721 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range721Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range721Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range721 {R J : Nat}
    (hR : 721 ≤ R ∧ R < 723) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range721Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range721Keys erdos1011PriceS10A5L7Range721Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range721
