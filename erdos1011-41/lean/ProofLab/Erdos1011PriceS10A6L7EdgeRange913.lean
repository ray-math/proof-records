import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange913Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange913Table : List Erdos1011PriceWitness := [
  ⟨913, 1, 8, 6, 38⟩,
  ⟨913, 16, 8, 6, 38⟩,
  ⟨913, 17, 6, 6, 60⟩,
  ⟨913, 128, 6, 8, 40⟩,
  ⟨913, 129, 6, 8, 60⟩,
  ⟨913, 144, 6, 8, 60⟩,
  ⟨913, 145, 6, 8, 68⟩,
  ⟨913, 256, 6, 8, 40⟩,
  ⟨913, 257, 6, 8, 60⟩,
  ⟨913, 272, 6, 8, 60⟩,
  ⟨913, 273, 6, 8, 68⟩,
  ⟨913, 384, 6, 8, 60⟩,
  ⟨913, 385, 6, 10, 70⟩,
  ⟨913, 400, 6, 10, 70⟩,
  ⟨913, 401, 6, 10, 68⟩,
  ⟨913, 512, 6, 8, 40⟩,
  ⟨913, 513, 6, 8, 60⟩,
  ⟨913, 528, 6, 8, 60⟩,
  ⟨913, 529, 6, 8, 68⟩,
  ⟨913, 640, 6, 8, 60⟩,
  ⟨913, 641, 6, 10, 70⟩,
  ⟨913, 656, 6, 10, 70⟩,
  ⟨913, 657, 6, 10, 68⟩,
  ⟨913, 768, 6, 8, 60⟩,
  ⟨913, 769, 6, 10, 70⟩,
  ⟨913, 784, 6, 10, 70⟩,
  ⟨913, 785, 6, 10, 68⟩,
  ⟨913, 896, 4, 10, 66⟩,
  ⟨913, 897, 4, 10, 68⟩,
  ⟨913, 912, 4, 10, 68⟩,
  ⟨913, 913, 0, 12, 60⟩,
  ⟨914, 2, 8, 6, 38⟩,
  ⟨914, 16, 8, 6, 38⟩,
  ⟨914, 18, 6, 6, 60⟩,
  ⟨914, 128, 6, 8, 40⟩,
  ⟨914, 130, 6, 8, 60⟩,
  ⟨914, 144, 6, 8, 60⟩,
  ⟨914, 146, 6, 8, 68⟩,
  ⟨914, 256, 6, 8, 40⟩,
  ⟨914, 258, 6, 8, 60⟩,
  ⟨914, 272, 6, 8, 60⟩,
  ⟨914, 274, 6, 8, 68⟩,
  ⟨914, 384, 6, 8, 60⟩,
  ⟨914, 386, 6, 10, 70⟩,
  ⟨914, 400, 6, 10, 70⟩,
  ⟨914, 402, 6, 10, 68⟩,
  ⟨914, 512, 6, 8, 40⟩,
  ⟨914, 514, 6, 8, 60⟩,
  ⟨914, 528, 6, 8, 60⟩,
  ⟨914, 530, 6, 8, 68⟩,
  ⟨914, 640, 6, 8, 60⟩,
  ⟨914, 642, 6, 10, 70⟩,
  ⟨914, 656, 6, 10, 70⟩,
  ⟨914, 658, 6, 10, 68⟩,
  ⟨914, 768, 6, 8, 60⟩,
  ⟨914, 770, 6, 10, 70⟩,
  ⟨914, 784, 6, 10, 70⟩,
  ⟨914, 786, 6, 10, 68⟩,
  ⟨914, 896, 4, 10, 66⟩,
  ⟨914, 898, 4, 10, 68⟩,
  ⟨914, 912, 4, 10, 68⟩,
  ⟨914, 914, 0, 12, 60⟩]

theorem erdos1011PriceS10A6L7EdgeRange913Keys : erdos1011PriceS10A6L7EdgeRange913Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange913Domain 913 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange913Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange913Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange913 {R J : Nat}
    (hR : 913 ≤ R ∧ R < 915) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange913Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange913Keys erdos1011PriceS10A6L7EdgeRange913Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange913
