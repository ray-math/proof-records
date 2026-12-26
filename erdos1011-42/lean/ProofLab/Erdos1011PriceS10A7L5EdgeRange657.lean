import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange657Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange657Table : List Erdos1011PriceWitness := [
  ⟨657, 1, 10, 10, 44⟩,
  ⟨657, 16, 10, 10, 44⟩,
  ⟨657, 128, 10, 10, 44⟩,
  ⟨657, 129, 10, 12, 66⟩,
  ⟨657, 144, 10, 12, 66⟩,
  ⟨657, 512, 10, 10, 44⟩,
  ⟨657, 513, 10, 12, 66⟩,
  ⟨657, 528, 10, 12, 66⟩,
  ⟨657, 640, 8, 12, 66⟩,
  ⟨657, 641, 8, 12, 70⟩,
  ⟨657, 656, 8, 12, 70⟩,
  ⟨658, 2, 10, 8, 48⟩,
  ⟨658, 16, 10, 8, 48⟩,
  ⟨658, 18, 10, 10, 68⟩,
  ⟨658, 128, 10, 12, 46⟩,
  ⟨658, 130, 10, 12, 68⟩,
  ⟨658, 144, 10, 12, 68⟩,
  ⟨658, 146, 10, 12, 70⟩,
  ⟨658, 512, 10, 12, 46⟩,
  ⟨658, 514, 10, 12, 68⟩,
  ⟨658, 528, 10, 12, 68⟩,
  ⟨658, 530, 10, 12, 70⟩,
  ⟨658, 640, 8, 12, 64⟩,
  ⟨658, 642, 8, 12, 68⟩,
  ⟨658, 656, 8, 12, 68⟩,
  ⟨658, 658, 0, 14, 56⟩,
  ⟨659, 1, 10, 10, 50⟩,
  ⟨659, 2, 10, 8, 50⟩,
  ⟨659, 16, 10, 8, 50⟩,
  ⟨659, 18, 8, 10, 80⟩,
  ⟨659, 128, 10, 10, 50⟩,
  ⟨659, 129, 8, 10, 80⟩,
  ⟨659, 130, 8, 10, 80⟩,
  ⟨659, 144, 8, 10, 80⟩,
  ⟨659, 146, 8, 10, 92⟩,
  ⟨659, 512, 10, 10, 50⟩,
  ⟨659, 513, 8, 10, 80⟩,
  ⟨659, 514, 8, 10, 80⟩,
  ⟨659, 528, 8, 10, 80⟩,
  ⟨659, 530, 8, 10, 92⟩,
  ⟨659, 640, 8, 10, 80⟩,
  ⟨659, 641, 8, 12, 92⟩,
  ⟨659, 642, 8, 12, 92⟩,
  ⟨659, 656, 8, 12, 92⟩,
  ⟨659, 658, 8, 12, 90⟩,
  ⟨660, 4, 10, 8, 48⟩,
  ⟨660, 16, 10, 8, 48⟩,
  ⟨660, 20, 10, 10, 68⟩,
  ⟨660, 128, 10, 12, 46⟩,
  ⟨660, 132, 10, 12, 68⟩,
  ⟨660, 144, 10, 12, 68⟩,
  ⟨660, 148, 10, 12, 70⟩,
  ⟨660, 512, 10, 12, 46⟩,
  ⟨660, 516, 10, 12, 68⟩,
  ⟨660, 528, 10, 12, 68⟩,
  ⟨660, 532, 10, 12, 70⟩,
  ⟨660, 640, 8, 12, 64⟩,
  ⟨660, 644, 8, 12, 68⟩,
  ⟨660, 656, 8, 12, 68⟩,
  ⟨660, 660, 0, 14, 56⟩]

theorem erdos1011PriceS10A7L5EdgeRange657Keys : erdos1011PriceS10A7L5EdgeRange657Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange657Domain 657 4 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange657Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange657Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange657 {R J : Nat}
    (hR : 657 ≤ R ∧ R < 661) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange657Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange657Keys erdos1011PriceS10A7L5EdgeRange657Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange657
