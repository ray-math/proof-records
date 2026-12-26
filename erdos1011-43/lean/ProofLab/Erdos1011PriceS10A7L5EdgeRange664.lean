import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange664Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange664Table : List Erdos1011PriceWitness := [
  ⟨664, 8, 10, 10, 44⟩,
  ⟨664, 16, 10, 10, 44⟩,
  ⟨664, 128, 10, 10, 44⟩,
  ⟨664, 136, 10, 12, 66⟩,
  ⟨664, 144, 10, 12, 66⟩,
  ⟨664, 512, 10, 10, 44⟩,
  ⟨664, 520, 10, 12, 66⟩,
  ⟨664, 528, 10, 12, 66⟩,
  ⟨664, 640, 8, 12, 66⟩,
  ⟨664, 648, 8, 12, 70⟩,
  ⟨664, 656, 8, 12, 70⟩,
  ⟨665, 1, 10, 8, 50⟩,
  ⟨665, 8, 10, 8, 50⟩,
  ⟨665, 9, 8, 10, 80⟩,
  ⟨665, 16, 10, 10, 50⟩,
  ⟨665, 128, 10, 10, 50⟩,
  ⟨665, 129, 8, 10, 80⟩,
  ⟨665, 136, 8, 10, 80⟩,
  ⟨665, 137, 8, 10, 92⟩,
  ⟨665, 144, 8, 10, 80⟩,
  ⟨665, 512, 10, 10, 50⟩,
  ⟨665, 513, 8, 10, 80⟩,
  ⟨665, 520, 8, 10, 80⟩,
  ⟨665, 521, 8, 10, 92⟩,
  ⟨665, 528, 8, 10, 80⟩,
  ⟨665, 640, 8, 10, 80⟩,
  ⟨665, 641, 8, 12, 92⟩,
  ⟨665, 648, 8, 12, 92⟩,
  ⟨665, 649, 8, 12, 90⟩,
  ⟨665, 656, 8, 12, 92⟩,
  ⟨666, 2, 10, 6, 52⟩,
  ⟨666, 8, 10, 8, 54⟩,
  ⟨666, 10, 10, 8, 84⟩,
  ⟨666, 16, 10, 8, 54⟩,
  ⟨666, 18, 10, 8, 84⟩,
  ⟨666, 128, 10, 10, 54⟩,
  ⟨666, 130, 10, 10, 84⟩,
  ⟨666, 136, 10, 10, 86⟩,
  ⟨666, 138, 10, 10, 98⟩,
  ⟨666, 144, 10, 10, 86⟩,
  ⟨666, 146, 10, 10, 98⟩,
  ⟨666, 512, 10, 10, 54⟩,
  ⟨666, 514, 10, 10, 84⟩,
  ⟨666, 520, 10, 10, 86⟩,
  ⟨666, 522, 10, 10, 98⟩,
  ⟨666, 528, 10, 10, 86⟩,
  ⟨666, 530, 10, 10, 98⟩,
  ⟨666, 640, 8, 12, 78⟩,
  ⟨666, 642, 8, 12, 90⟩,
  ⟨666, 648, 6, 12, 90⟩,
  ⟨666, 650, 8, 12, 88⟩,
  ⟨666, 656, 6, 12, 90⟩,
  ⟨666, 658, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange664Keys : erdos1011PriceS10A7L5EdgeRange664Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange664Domain 664 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange664Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange664Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange664 {R J : Nat}
    (hR : 664 ≤ R ∧ R < 667) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange664Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange664Keys erdos1011PriceS10A7L5EdgeRange664Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange664
