import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange792Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange792Table : List Erdos1011PriceWitness := [
  ⟨792, 8, 10, 10, 44⟩,
  ⟨792, 16, 10, 10, 44⟩,
  ⟨792, 256, 10, 10, 44⟩,
  ⟨792, 264, 10, 12, 66⟩,
  ⟨792, 272, 10, 12, 66⟩,
  ⟨792, 512, 10, 10, 44⟩,
  ⟨792, 520, 10, 12, 66⟩,
  ⟨792, 528, 10, 12, 66⟩,
  ⟨792, 768, 8, 12, 66⟩,
  ⟨792, 776, 8, 12, 70⟩,
  ⟨792, 784, 8, 12, 70⟩,
  ⟨793, 1, 10, 8, 50⟩,
  ⟨793, 8, 10, 8, 50⟩,
  ⟨793, 9, 8, 10, 80⟩,
  ⟨793, 16, 10, 10, 50⟩,
  ⟨793, 256, 10, 10, 50⟩,
  ⟨793, 257, 8, 10, 80⟩,
  ⟨793, 264, 8, 10, 80⟩,
  ⟨793, 265, 8, 10, 92⟩,
  ⟨793, 272, 8, 10, 80⟩,
  ⟨793, 512, 10, 10, 50⟩,
  ⟨793, 513, 8, 10, 80⟩,
  ⟨793, 520, 8, 10, 80⟩,
  ⟨793, 521, 8, 10, 92⟩,
  ⟨793, 528, 8, 10, 80⟩,
  ⟨793, 768, 8, 10, 80⟩,
  ⟨793, 769, 8, 12, 92⟩,
  ⟨793, 776, 8, 12, 92⟩,
  ⟨793, 777, 8, 12, 90⟩,
  ⟨793, 784, 8, 12, 92⟩,
  ⟨794, 2, 10, 6, 52⟩,
  ⟨794, 8, 10, 8, 54⟩,
  ⟨794, 10, 10, 8, 84⟩,
  ⟨794, 16, 10, 8, 54⟩,
  ⟨794, 18, 10, 8, 84⟩,
  ⟨794, 256, 10, 10, 54⟩,
  ⟨794, 258, 10, 10, 84⟩,
  ⟨794, 264, 10, 10, 86⟩,
  ⟨794, 266, 10, 10, 98⟩,
  ⟨794, 272, 10, 10, 86⟩,
  ⟨794, 274, 10, 10, 98⟩,
  ⟨794, 512, 10, 10, 54⟩,
  ⟨794, 514, 10, 10, 84⟩,
  ⟨794, 520, 10, 10, 86⟩,
  ⟨794, 522, 10, 10, 98⟩,
  ⟨794, 528, 10, 10, 86⟩,
  ⟨794, 530, 10, 10, 98⟩,
  ⟨794, 768, 8, 12, 78⟩,
  ⟨794, 770, 8, 12, 90⟩,
  ⟨794, 776, 6, 12, 90⟩,
  ⟨794, 778, 8, 12, 88⟩,
  ⟨794, 784, 6, 12, 90⟩,
  ⟨794, 786, 8, 12, 88⟩]

theorem erdos1011PriceS10A7L5EdgeRange792Keys : erdos1011PriceS10A7L5EdgeRange792Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange792Domain 792 3 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange792Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange792Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange792 {R J : Nat}
    (hR : 792 ≤ R ∧ R < 795) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange792Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange792Keys erdos1011PriceS10A7L5EdgeRange792Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange792
