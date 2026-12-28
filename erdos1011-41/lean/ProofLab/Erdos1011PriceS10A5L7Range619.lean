import ProofLab.Erdos1011PriceS10A5L7Base

def erdos1011PriceS10A5L7Range619Domain : List Nat := (erdos1011CapUniverse 10 7 5).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A5L7Range619Table : List Erdos1011PriceWitness := [
  ⟨619, 1, 8, 8, 54⟩,
  ⟨619, 2, 8, 6, 54⟩,
  ⟨619, 8, 8, 4, 52⟩,
  ⟨619, 9, 8, 8, 86⟩,
  ⟨619, 10, 8, 6, 86⟩,
  ⟨619, 32, 8, 6, 54⟩,
  ⟨619, 33, 8, 8, 88⟩,
  ⟨619, 34, 8, 8, 86⟩,
  ⟨619, 40, 8, 6, 86⟩,
  ⟨619, 41, 8, 8, 106⟩,
  ⟨619, 42, 8, 8, 104⟩,
  ⟨619, 64, 8, 8, 54⟩,
  ⟨619, 66, 8, 8, 88⟩,
  ⟨619, 72, 8, 8, 86⟩,
  ⟨619, 74, 8, 8, 106⟩,
  ⟨619, 512, 8, 8, 54⟩,
  ⟨619, 513, 6, 10, 84⟩,
  ⟨619, 514, 8, 8, 88⟩,
  ⟨619, 520, 8, 8, 86⟩,
  ⟨619, 521, 6, 10, 100⟩,
  ⟨619, 522, 8, 8, 106⟩,
  ⟨619, 544, 8, 8, 88⟩,
  ⟨619, 545, 6, 10, 98⟩,
  ⟨619, 546, 8, 10, 106⟩,
  ⟨619, 552, 8, 8, 106⟩,
  ⟨619, 553, 6, 10, 102⟩,
  ⟨619, 554, 8, 10, 108⟩,
  ⟨619, 576, 6, 10, 84⟩,
  ⟨619, 578, 6, 10, 98⟩,
  ⟨619, 584, 6, 10, 100⟩,
  ⟨619, 586, 6, 10, 102⟩,
  ⟨620, 4, 8, 8, 48⟩,
  ⟨620, 8, 8, 8, 48⟩,
  ⟨620, 32, 8, 8, 48⟩,
  ⟨620, 36, 8, 8, 74⟩,
  ⟨620, 40, 8, 8, 76⟩,
  ⟨620, 64, 8, 8, 48⟩,
  ⟨620, 68, 8, 10, 72⟩,
  ⟨620, 72, 8, 8, 74⟩,
  ⟨620, 512, 8, 10, 46⟩,
  ⟨620, 516, 8, 10, 70⟩,
  ⟨620, 520, 8, 10, 72⟩,
  ⟨620, 544, 8, 10, 72⟩,
  ⟨620, 548, 8, 10, 80⟩,
  ⟨620, 552, 8, 10, 82⟩,
  ⟨620, 576, 8, 10, 70⟩,
  ⟨620, 580, 6, 10, 74⟩,
  ⟨620, 584, 8, 10, 80⟩,
  ⟨621, 1, 8, 6, 52⟩,
  ⟨621, 4, 8, 6, 52⟩,
  ⟨621, 5, 8, 8, 86⟩,
  ⟨621, 8, 8, 6, 52⟩,
  ⟨621, 9, 8, 8, 84⟩,
  ⟨621, 32, 8, 6, 52⟩,
  ⟨621, 33, 8, 8, 84⟩,
  ⟨621, 36, 8, 8, 84⟩,
  ⟨621, 37, 8, 8, 104⟩,
  ⟨621, 40, 8, 8, 86⟩,
  ⟨621, 41, 8, 8, 104⟩,
  ⟨621, 64, 8, 8, 52⟩,
  ⟨621, 68, 6, 8, 86⟩,
  ⟨621, 72, 6, 8, 86⟩,
  ⟨621, 512, 8, 8, 52⟩,
  ⟨621, 513, 6, 8, 86⟩,
  ⟨621, 516, 6, 8, 86⟩,
  ⟨621, 517, 6, 10, 100⟩,
  ⟨621, 520, 6, 8, 86⟩,
  ⟨621, 521, 6, 10, 100⟩,
  ⟨621, 544, 6, 8, 86⟩,
  ⟨621, 545, 6, 10, 100⟩,
  ⟨621, 548, 6, 10, 100⟩,
  ⟨621, 549, 6, 10, 102⟩,
  ⟨621, 552, 6, 10, 100⟩,
  ⟨621, 553, 6, 10, 102⟩,
  ⟨621, 576, 6, 10, 76⟩,
  ⟨621, 580, 6, 10, 90⟩,
  ⟨621, 584, 6, 10, 90⟩]

theorem erdos1011PriceS10A5L7Range619Keys : erdos1011PriceS10A5L7Range619Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A5L7Range619Domain 619 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A5L7Range619Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 5) erdos1011PriceS10A5L7Limit erdos1011PriceS10A5L7Bad erdos1011PriceS10A5L7Range619Table = true := by
  decide +kernel

theorem erdos1011PriceS10A5L7Range619 {R J : Nat}
    (hR : 619 ≤ R ∧ R < 622) (hJ : J ∈ erdos1011CapUniverse 10 7 5)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 5) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A5L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A5L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A5L7Range619Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A5L7Range619Keys erdos1011PriceS10A5L7Range619Check hR hJdom hsub

#print axioms erdos1011PriceS10A5L7Range619
