import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange405Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange405Table : List Erdos1011PriceWitness := [
  ⟨405, 1, 8, 6, 48⟩,
  ⟨405, 4, 8, 6, 46⟩,
  ⟨405, 5, 8, 6, 72⟩,
  ⟨405, 16, 8, 6, 48⟩,
  ⟨405, 17, 8, 6, 72⟩,
  ⟨405, 20, 8, 6, 72⟩,
  ⟨405, 21, 8, 8, 80⟩,
  ⟨405, 128, 8, 10, 46⟩,
  ⟨405, 129, 8, 10, 72⟩,
  ⟨405, 132, 8, 8, 72⟩,
  ⟨405, 133, 8, 10, 82⟩,
  ⟨405, 144, 8, 10, 72⟩,
  ⟨405, 145, 8, 10, 82⟩,
  ⟨405, 148, 8, 10, 82⟩,
  ⟨405, 149, 8, 10, 76⟩,
  ⟨405, 256, 8, 10, 46⟩,
  ⟨405, 257, 8, 10, 72⟩,
  ⟨405, 260, 8, 8, 72⟩,
  ⟨405, 261, 8, 10, 82⟩,
  ⟨405, 272, 8, 10, 72⟩,
  ⟨405, 273, 8, 10, 82⟩,
  ⟨405, 276, 8, 10, 82⟩,
  ⟨405, 277, 8, 10, 76⟩,
  ⟨405, 384, 6, 10, 64⟩,
  ⟨405, 385, 4, 10, 74⟩,
  ⟨405, 388, 6, 10, 74⟩,
  ⟨405, 389, 4, 10, 74⟩,
  ⟨405, 400, 4, 10, 74⟩,
  ⟨405, 401, 4, 10, 68⟩,
  ⟨405, 404, 4, 10, 74⟩,
  ⟨405, 405, 0, 12, 60⟩,
  ⟨406, 2, 8, 8, 44⟩,
  ⟨406, 4, 8, 6, 44⟩,
  ⟨406, 16, 8, 6, 42⟩,
  ⟨406, 18, 8, 8, 68⟩,
  ⟨406, 20, 8, 8, 68⟩,
  ⟨406, 128, 8, 8, 44⟩,
  ⟨406, 130, 8, 10, 70⟩,
  ⟨406, 132, 8, 8, 70⟩,
  ⟨406, 144, 8, 8, 68⟩,
  ⟨406, 146, 8, 10, 80⟩,
  ⟨406, 148, 8, 10, 80⟩,
  ⟨406, 256, 8, 8, 44⟩,
  ⟨406, 258, 8, 10, 70⟩,
  ⟨406, 260, 8, 8, 70⟩,
  ⟨406, 272, 8, 8, 68⟩,
  ⟨406, 274, 8, 10, 80⟩,
  ⟨406, 276, 8, 10, 80⟩,
  ⟨406, 384, 6, 10, 64⟩,
  ⟨406, 386, 6, 10, 74⟩,
  ⟨406, 388, 6, 10, 74⟩,
  ⟨406, 400, 6, 10, 74⟩,
  ⟨406, 402, 6, 10, 74⟩,
  ⟨406, 404, 6, 10, 76⟩]

theorem erdos1011PriceS10A6L7EdgeRange405Keys : erdos1011PriceS10A6L7EdgeRange405Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange405Domain 405 2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange405Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange405Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange405 {R J : Nat}
    (hR : 405 ≤ R ∧ R < 407) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange405Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange405Keys erdos1011PriceS10A6L7EdgeRange405Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange405
