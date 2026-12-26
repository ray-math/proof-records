import ProofLab.Erdos1011PriceS10A7L5EdgeBase

def erdos1011PriceS10A7L5EdgeRange913Domain : List Nat := (erdos1011CapUniverse 10 5 7).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A7L5EdgeRange913Table : List Erdos1011PriceWitness := [
  ⟨913, 1, 8, 8, 46⟩,
  ⟨913, 16, 8, 8, 46⟩,
  ⟨913, 128, 8, 8, 46⟩,
  ⟨913, 129, 8, 10, 72⟩,
  ⟨913, 144, 8, 10, 72⟩,
  ⟨913, 256, 8, 8, 46⟩,
  ⟨913, 257, 8, 10, 72⟩,
  ⟨913, 272, 8, 10, 72⟩,
  ⟨913, 384, 8, 10, 72⟩,
  ⟨913, 385, 8, 10, 86⟩,
  ⟨913, 400, 8, 10, 86⟩,
  ⟨913, 512, 8, 8, 46⟩,
  ⟨913, 513, 8, 10, 72⟩,
  ⟨913, 528, 8, 10, 72⟩,
  ⟨913, 640, 8, 10, 72⟩,
  ⟨913, 641, 8, 10, 86⟩,
  ⟨913, 656, 8, 10, 86⟩,
  ⟨913, 768, 8, 10, 72⟩,
  ⟨913, 769, 8, 10, 86⟩,
  ⟨913, 784, 8, 10, 86⟩,
  ⟨913, 896, 6, 12, 82⟩,
  ⟨913, 897, 6, 12, 82⟩,
  ⟨913, 912, 6, 12, 82⟩,
  ⟨914, 2, 10, 6, 48⟩,
  ⟨914, 16, 10, 6, 48⟩,
  ⟨914, 18, 8, 8, 76⟩,
  ⟨914, 128, 8, 10, 50⟩,
  ⟨914, 130, 8, 10, 76⟩,
  ⟨914, 144, 8, 10, 76⟩,
  ⟨914, 146, 8, 10, 86⟩,
  ⟨914, 256, 8, 10, 50⟩,
  ⟨914, 258, 8, 10, 76⟩,
  ⟨914, 272, 8, 10, 76⟩,
  ⟨914, 274, 8, 10, 86⟩,
  ⟨914, 384, 8, 10, 76⟩,
  ⟨914, 386, 8, 10, 88⟩,
  ⟨914, 400, 8, 10, 88⟩,
  ⟨914, 402, 8, 12, 84⟩,
  ⟨914, 512, 8, 10, 50⟩,
  ⟨914, 514, 8, 10, 76⟩,
  ⟨914, 528, 8, 10, 76⟩,
  ⟨914, 530, 8, 10, 86⟩,
  ⟨914, 640, 8, 10, 76⟩,
  ⟨914, 642, 8, 10, 88⟩,
  ⟨914, 656, 8, 10, 88⟩,
  ⟨914, 658, 8, 12, 84⟩,
  ⟨914, 768, 8, 10, 76⟩,
  ⟨914, 770, 8, 10, 88⟩,
  ⟨914, 784, 8, 10, 88⟩,
  ⟨914, 786, 8, 12, 84⟩,
  ⟨914, 896, 6, 12, 80⟩,
  ⟨914, 898, 4, 12, 80⟩,
  ⟨914, 912, 4, 12, 80⟩,
  ⟨914, 914, 0, 12, 70⟩]

theorem erdos1011PriceS10A7L5EdgeRange913Keys : erdos1011PriceS10A7L5EdgeRange913Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A7L5EdgeRange913Domain 913 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A7L5EdgeRange913Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 5 7) erdos1011PriceS10A7L5EdgeLimit erdos1011PriceS10A7L5EdgeBad erdos1011PriceS10A7L5EdgeRange913Table = true := by
  decide +kernel

theorem erdos1011PriceS10A7L5EdgeRange913 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 915) (hJ : J ∈ erdos1011CapUniverse 10 5 7)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 5 7) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A7L5EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A7L5EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A7L5EdgeRange913Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A7L5EdgeRange913Keys erdos1011PriceS10A7L5EdgeRange913Check hR hJdom hsub

#print axioms erdos1011PriceS10A7L5EdgeRange913
