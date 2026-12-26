import ProofLab.Erdos1011PriceS10A6L7EdgeBase

def erdos1011PriceS10A6L7EdgeRange883Domain : List Nat := (erdos1011CapUniverse 10 7 6).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A6L7EdgeRange883Table : List Erdos1011PriceWitness := [
  ⟨883, 1, 6, 6, 42⟩,
  ⟨883, 2, 6, 4, 42⟩,
  ⟨883, 16, 6, 4, 42⟩,
  ⟨883, 17, 4, 6, 72⟩,
  ⟨883, 18, 4, 6, 72⟩,
  ⟨883, 32, 6, 6, 42⟩,
  ⟨883, 33, 4, 6, 72⟩,
  ⟨883, 34, 4, 6, 72⟩,
  ⟨883, 64, 6, 6, 42⟩,
  ⟨883, 66, 4, 6, 72⟩,
  ⟨883, 80, 4, 6, 72⟩,
  ⟨883, 82, 4, 6, 88⟩,
  ⟨883, 256, 6, 6, 42⟩,
  ⟨883, 257, 4, 6, 72⟩,
  ⟨883, 258, 4, 6, 72⟩,
  ⟨883, 272, 4, 6, 72⟩,
  ⟨883, 273, 4, 8, 88⟩,
  ⟨883, 274, 4, 6, 88⟩,
  ⟨883, 288, 4, 6, 72⟩,
  ⟨883, 289, 4, 8, 88⟩,
  ⟨883, 290, 4, 8, 88⟩,
  ⟨883, 320, 4, 6, 72⟩,
  ⟨883, 322, 4, 8, 88⟩,
  ⟨883, 336, 4, 8, 88⟩,
  ⟨883, 338, 4, 8, 98⟩,
  ⟨883, 512, 6, 6, 42⟩,
  ⟨883, 513, 4, 6, 72⟩,
  ⟨883, 514, 4, 6, 72⟩,
  ⟨883, 528, 4, 6, 72⟩,
  ⟨883, 529, 4, 8, 88⟩,
  ⟨883, 530, 4, 6, 88⟩,
  ⟨883, 544, 4, 6, 72⟩,
  ⟨883, 545, 4, 8, 88⟩,
  ⟨883, 546, 4, 8, 88⟩,
  ⟨883, 576, 4, 6, 72⟩,
  ⟨883, 578, 4, 8, 88⟩,
  ⟨883, 592, 4, 8, 88⟩,
  ⟨883, 594, 4, 8, 98⟩,
  ⟨883, 768, 4, 6, 72⟩,
  ⟨883, 769, 4, 8, 88⟩,
  ⟨883, 770, 4, 8, 88⟩,
  ⟨883, 784, 4, 8, 88⟩,
  ⟨883, 785, 4, 10, 100⟩,
  ⟨883, 786, 4, 8, 98⟩,
  ⟨883, 800, 4, 8, 88⟩,
  ⟨883, 801, 4, 10, 100⟩,
  ⟨883, 802, 4, 10, 100⟩,
  ⟨883, 832, 4, 8, 88⟩,
  ⟨883, 834, 4, 10, 100⟩,
  ⟨883, 848, 4, 10, 100⟩,
  ⟨883, 850, 4, 10, 104⟩]

theorem erdos1011PriceS10A6L7EdgeRange883Keys : erdos1011PriceS10A6L7EdgeRange883Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A6L7EdgeRange883Domain 883 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem erdos1011PriceS10A6L7EdgeRange883Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 6) erdos1011PriceS10A6L7EdgeLimit erdos1011PriceS10A6L7EdgeBad erdos1011PriceS10A6L7EdgeRange883Table = true := by
  decide +kernel

theorem erdos1011PriceS10A6L7EdgeRange883 {R J : Nat}
    (hR : 883 ≤ R ∧ R < 884) (hJ : J ∈ erdos1011CapUniverse 10 7 6)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 6) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A6L7EdgeLimit R ∨ (R,J) ∈ erdos1011PriceS10A6L7EdgeBad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A6L7EdgeRange883Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A6L7EdgeRange883Keys erdos1011PriceS10A6L7EdgeRange883Check hR hJdom hsub

#print axioms erdos1011PriceS10A6L7EdgeRange883
